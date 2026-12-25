import CoulombR3.Section4.MarginalTheorem
import CoulombR3.Section2.TowerClassical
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


/-- The characteristic and the one-particle density in the original
physical units. The interval length carries no normalization constraint. -/
structure Evolution (T : ℝ) where
  f : ℝ → PhasePoint → ℝ
  Φ : ℝ → PhasePoint → PhasePoint
  joint : Continuous (uncurry Φ)

namespace Evolution
variable (F : Evolution T)

def law (t : ℝ) := phaseDensity (F.f t)
abbrev ensemble (n : ℕ) := copies (F.law 0) n

structure Valid (P : ClassicalDensity T) : Prop where
  fit : ∀ t ∈ Icc 0 T, F.f t = P.f t
  start : ∀ z, F.Φ 0 z = z
  ode : ∀ t ∈ Icc 0 T, ∀ z,
    F.Φ t z = z + ∫ s in (0:ℝ)..t, ((F.Φ s z).2,selfField P.f s (F.Φ s z).1)
  volume : ∀ t ∈ Icc 0 T, MeasurePreserving (F.Φ t) MeasureTheory.volume MeasureTheory.volume
  transport : ∀ t ∈ Icc 0 T, MeasurePreserving (F.Φ t) (F.law 0) (F.law t)

def ofBackground (B : ExtendedBackground)
    (h : Continuous (uncurry B.Φ)) : Evolution B.T := ⟨B.f,B.Φ,h⟩

def ofSolution (G : Solution a T) : Evolution T := ofBackground G.extended G.joint

theorem ofSolution_valid (G : Solution a T) (P : ClassicalDensity T)
    (f : P.f = G.f) (e : selfField P.f = G.E) : (ofSolution G).Valid P := by
  refine ⟨fun t ht => (G.f_eq ht).trans (congrFun f.symm t), G.base.Phi_zero,?_,
    fun t ht => G.preserves ht, fun t ht => ⟨G.extended.hΦ_meas t,G.extended.hΦ_transport t ht⟩⟩
  intro t ht z
  rw [e]
  exact G.eqn z ht

def characteristic (z : PhasePoint) : Path T PhasePoint :=
  ⟨fun t => F.Φ t z,F.joint.comp (continuous_subtypeVal.prodMk continuous_const)⟩

def independent (kn : k ≤ n) (x : State n) :=
  fun i : Fin k => F.characteristic (x (Fin.castLE kn i))

def gap (kn : k ≤ n) (x : State n) :=
  ‖Marginal.paths T kn x - F.independent kn x‖

def pathLaw := (F.law 0).map F.characteristic

def label (x : State n) (i : Fin n) (t : ℝ) :=
  ‖(run x t i).1 - (F.Φ t (x i)).1‖ + ‖(run x t i).2 - (F.Φ t (x i)).2‖

def mse (x : State n) :=
  (∑ i, bulkSupOn (fun t => F.label x i t ^ 2) T) / (n:ℝ)

def observed (x : State n) (t : ℝ) :=
  w2 (empirical (run x t)) (F.law t)

def kinetic (t : ℝ) := ∫ z, Energy.ke z ∂F.law t
def potential (t : ℝ) :=
  (1/2:ℝ) * (∫ q, Energy.pe q.1 q.2 ∂(F.law t).prod (F.law t))

def errors (x : State n) (t : ℝ) :=
  |Energy.kin (run x t) - F.kinetic t| + |Energy.pot (run x t) - F.potential t|

def peak (x : State n) := bulkSupOn (fun t => F.observed x t ^ 2 + F.errors x t) T

def distance (kn : k ≤ n) (t : ℝ) :=
  Marginal.tv (Marginal.trueLaw (F.law 0) kn t) (copies (F.law t) k)

def jointDist (kn : k ≤ n) (t : ℝ) :=
  jointW2 (Marginal.trueLaw (F.law 0) kn t) (copies (F.law t) k)
end Evolution

end
end CoulombR3.Section4.MeanField
