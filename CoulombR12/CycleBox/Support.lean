import CoulombR12.CycleBox.Observations

/-! Localization of the squared transition before reflection of any time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

def seen (K : Set PhasePoint) (U : Motion) (p q : ℝ) (s : ℝ) (z : PhasePoint × PhasePoint) :=
  z.1 ∈ K ∧ z.2 ∈ K ∧ below (4*p) (4*q) (U s z.1) (U s z.2)

lemma support (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    {U : Motion} {E : Set (PhasePoint × PhasePoint)} (e : MeasurableSet E)
    (sub : ∀ z, seen K U p q s z → seen K U r u t z → z ∈ E) :
    energy K U p q r u (s,t) ≤ (top p q * top r u) * volume E := by
  rw [Measure.volume_eq_prod,← lintegral_indicator_const e]
  apply lintegral_mono
  intro z
  change blur K (U s) (U s) p q z * blur K (U t) (U t) r u z ≤ _
  by_cases a : blur K (U s) (U s) p q z = 0
  · rw [a,zero_mul]; exact bot_le
  by_cases b : blur K (U t) (U t) r u z = 0
  · rw [b,mul_zero]; exact bot_le
  rw [indicator_of_mem (sub z (hit a) (hit b))]
  exact mul_le_mul' (cap pp qp) (cap rp up)

end
end CoulombR12.CycleBox
