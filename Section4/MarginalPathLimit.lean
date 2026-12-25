import CoulombR3.Section4.MarginalPathBound
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def PathConvergence (B : ExtendedBackground) (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
    (samples B (Fin n)).real {x | δ ≤ pathGap B kn x} < ζ

lemma bad_small (h : High B (fun _ => Rates.Good B C c ε)) :
    Tendsto (fun n => (samples B (Fin n)).real (event B C c ε n)ᶜ) atTop (𝓝 0) := by
  have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (event_high h).limit
  rw [ENNReal.toReal_zero] at v
  exact v

theorem path_limit (G : Background.Solution a T) (k : ℕ) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    PathConvergence G.extended k := by
  intro δ dp ζ zp
  have a := (((decay_power (show -1+ε < 0 by linarith)).const_mul (k:ℝ)).div_const (δ^2)).add
    (bad_small h)
  rw [mul_zero,zero_div,zero_add] at a
  filter_upwards [a.eventually (gt_mem_nhds zp),eventually_gt_atTop (0:ℕ)] with n b np kn
  exact (path_bound G kn (by exact_mod_cast np) C c ε dp).trans_lt b

end
end CoulombR3.Section4.Marginal
