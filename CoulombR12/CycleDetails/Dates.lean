import CoulombR12.OccupiedCycle.Enlargement

/-! Full signed date sets in encounter:cycle. The distinguished-gap event has no restriction on the total span. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CycleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section2.Background
open Returns OccupiedCycle
open CycleIntegral (orbits)
open CycleSpeed (touches)
open Lag (Circuit)
variable {V : Type} [Fintype V] {c : Circuit V} {i j e g : V}
    {a T B C D R M d η A U κ : ℝ} {K : Set PhasePoint} {F : FlowData a T}
    {p q t : V → ℝ} {W : Weights} {n m : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Force.go Density.move
set_option linter.unusedSectionVars false

def allowed (a T C : ℝ) (p q : V → ℝ) : Set (V → ℝ) :=
  {t | ∀ i, t i ∈ Icc (-a) T ∧ (t i < 0 → |t i| * q i ≤ C*p i)}

def span (a T C D : ℝ) (p q : V → ℝ) : Set (V → ℝ) :=
  allowed a T C p q ∩
    ({t | ∀ i j, |t i-t j| ≤ C*D} ∩ {t | ∃ i j, D ≤ |t i-t j|})

def spaced (c : Circuit V) (a T C d : ℝ) (p q : V → ℝ) (i : V) : Set (V → ℝ) :=
  allowed a T C p q ∩ {t | d ≤ Lag.gap c t i}

theorem allowed_meas (a T C : ℝ) (p q : V → ℝ) : MeasurableSet (allowed a T C p q) := by
  unfold allowed
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have e : {t : V → ℝ | t i < 0 → |t i| * q i ≤ C*p i} =
      {t | 0 ≤ t i} ∪ {t | |t i| * q i ≤ C*p i} := by
    ext t
    simp only [mem_ofPred_eq,mem_union,imp_iff_not_or,not_lt]
  rw [ofPred_and,e]
  exact ((measurable_pi_apply i) measurableSet_Icc).inter
    ((measurableSet_le measurable_const (measurable_pi_apply i)).union
      (measurableSet_le (by fun_prop) measurable_const))

theorem span_meas (a T C D : ℝ) (p q : V → ℝ) : MeasurableSet (span a T C D p q) := by
  refine (allowed_meas ..).inter (MeasurableSet.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (by fun_prop) measurable_const
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const (by fun_prop)

theorem spaced_meas (c : Circuit V) (a T C d : ℝ) (p q : V → ℝ) (i : V) :
    MeasurableSet (spaced c a T C d p q i) :=
  (allowed_meas ..).inter (measurableSet_le measurable_const (by unfold Lag.gap;fun_prop))

end
end CoulombR12.CycleDetails
