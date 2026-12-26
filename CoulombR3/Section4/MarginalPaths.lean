import CoulombR3.Section4.MarginalShares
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


def characteristic (B : ExtendedBackground) (z : PhasePoint) : Path B.T PhasePoint :=
  ⟨fun u => B.Φ u z, continuousOn_iff_continuous_domRestrict.mp
    ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z))⟩

lemma characteristic_m (B : ExtendedBackground) : Measurable (characteristic B) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => B.hΦ_meas _

def pathLaw (B : ExtendedBackground) := (law B 0).map (characteristic B)
lemma path_prob (B : ExtendedBackground) : IsProbabilityMeasure (pathLaw B) :=
  (Measure.isProbabilityMeasure_map_iff (characteristic_m B).aemeasurable).mpr (prob (origin B))

def independent (B : ExtendedBackground) (kn : k ≤ n) (x : State n) :=
  fun i : Fin k => characteristic B (x (Fin.castLE kn i))

theorem independent_law (B : ExtendedBackground) (kn : k ≤ n) :
    MeasurePreserving (independent B kn) (samples B (Fin n)) (copies (pathLaw B) k) := by
  have := prob (origin B)
  have := path_prob B
  have l : MeasurePreserving (characteristic B) (law B 0) (pathLaw B) :=
    ⟨characteristic_m B,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin k => law B 0) (fun _ => pathLaw B)
    (f:=fun _ => characteristic B) (fun _ => l)).comp
    (select_preserve (law B 0) (Fin.castLEEmb kn).injective)

lemma run_on (x : State n) (i : Fin n) (T : ℝ) :
    ContinuousOn (fun t => run x t i) (Icc 0 T) := by
  by_cases h : x ∈ safe 0
  · have np : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    exact continuousOn_pi.mp ((run_spec np h).2.1.mono Icc_subset_Ici_self) i
  simp_rw [idle h]
  exact continuousOn_const

def paths (T : ℝ) (kn : k ≤ n) (x : State n) (i : Fin k) : Path T PhasePoint :=
  ⟨fun t => run x t (Fin.castLE kn i),
    continuousOn_iff_continuous_domRestrict.mp (run_on x _ T)⟩

lemma paths_m (T : ℝ) (kn : k ≤ n) :
    Measurable (fun x : State n => paths T kn x) := by
  apply Measurable.of_eval
  intro i
  have np : 0 < (n:ℝ) := by exact_mod_cast ((Nat.zero_le i.val).trans_lt i.isLt).trans_le kn
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply (Fin.castLE kn i)).comp (run_meas np t.property.1)

def pathGap (B : ExtendedBackground) (kn : k ≤ n) (x : State n) :=
  ‖paths B.T kn x - independent B kn x‖

lemma pathGap_m (B : ExtendedBackground) (kn : k ≤ n) : Measurable (pathGap B kn) :=
  ((paths_m B.T kn).sub (independent_law B kn).measurable).norm

end
end CoulombR3.Section4.Marginal
