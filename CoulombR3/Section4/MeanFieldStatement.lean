import CoulombR3.Section4.MeanFieldCore
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.MeanField
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Background TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : ClassicalDensity T} {G : Background.Solution a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}


namespace Evolution
variable (F : Evolution T)

/-- The *same* configuration must pass all the path, separation, empirical
measure, and energy tests. There is no conditioning on a selected group. -/
structure Good (ε c C : ℝ) (x : State n) : Prop where
  init : x ∈ safe 0
  mean : F.mse x ≤ (n:ℝ)^(-1+ε)
  phase : ∀ t ∈ Icc 0 T, ∀ i, ‖run x t i‖ ≤ C
  apart : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → c/n ≤ ‖diff (run x t) i j‖
  wasserstein : ∀ t ∈ Icc 0 T,
    c*(n:ℝ)^(-(1/6:ℝ)) ≤ F.observed x t ∧ F.observed x t ≤ C*(n:ℝ)^(-(1/6:ℝ))
  energy : ∀ t ∈ Icc 0 T, F.errors x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

variable {F} in
lemma Good.speed (h : F.Good ε c C x) (ht : t ∈ Icc 0 T) (i : Fin n) :
    ‖(run x t i).2‖ ≤ C := (norm_snd_le _).trans (h.phase _ ht i)

variable {F} in
lemma Good.energy_sup (h : F.Good ε c C x) (ht : 0 ≤ T) :
    bulkSupOn (F.errors x) T ≤ (n:ℝ)^(-(1/2:ℝ)+ε) := Energy.sup_le ht h.energy

def Success (ε c C d : ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
    1-C*(n:ℝ)^(-d) ≤ (F.ensemble n).real E ∧ ∀ x ∈ E, F.Good ε c C x

def PowerLimit (p : ℝ) :=
  (∀ᶠ n : ℕ in atTop, MemLp F.peak (ENNReal.ofReal p) (F.ensemble n)) ∧
  Tendsto (fun n => ∫ x, ‖F.peak x‖ ^ p ∂F.ensemble n) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm F.peak (ENNReal.ofReal p) (F.ensemble n)) atTop (𝓝 0)

def TotalVariation (ε C d : ℝ) :=
  ∀ {n k : ℕ}, 0 < k → ∀ kn : k ≤ n, ∀ t ∈ Icc 0 T,
    F.distance kn t ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))

variable {F} in
lemma TotalVariation.supremum (h : F.TotalVariation ε C d) (ht : 0 ≤ T)
    (kp : 0 < k) (kn : k ≤ n) :
    bulkSupOn (F.distance kn) T ≤
      C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2)) :=
  Energy.sup_le ht (h kp kn)

structure Fixed (k : ℕ) : Prop where
  independent : ∀ {n : ℕ} (kn : k ≤ n),
    MeasurePreserving (F.independent kn) (F.ensemble n) (copies F.pathLaw k)
  paths : ∀ δ : ℝ, 0 < δ → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
    (F.ensemble n).real {x | δ ≤ F.gap kn x} < ζ
  joint : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 T,
    F.jointDist kn t < δ

/-- All conclusions at the prescribed exponent. The probability and TV
bounds share their constants, uniformly in particle count and marginal size. -/
structure Outcome (ε : ℝ) : Prop where
  rates : ∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧
    F.Success ε c C d ∧ F.TotalVariation ε C d
  moments : ∀ p : ℝ, 1 ≤ p → p < 3 → F.PowerLimit p
  fixed : ∀ k : ℕ, F.Fixed k
end Evolution

def Global (ρ : Measure PhasePoint) :=
  ∀ n : ℕ, 0 < n → ∀ᵐ x ∂copies ρ n,
    run x 0 = x ∧ ContinuousOn (run x) (Ici 0) ∧
    ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (run x) (Particles.rhs (run x t)) (Ici 0) t ∧
      energy (run x t) = energy x ∧ run x t ∈ safe (radius x) ∧ run x t ∈ safe 0

theorem global_motion (I : Picard.Initial) : Global (phaseDensity I.p) := by
  intro n np
  rw [← I.initial]
  exact Averages.global I.extended (by exact_mod_cast np)

end
end CoulombR3.Section4.MeanField
