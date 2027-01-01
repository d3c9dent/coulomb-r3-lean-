import CoulombR12.Restriction.Margins

/-! Count feasible stamp vectors only on coordinates not already integrated in the joint estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open MixedPins (equal)
variable {I J : Type} [DecidableEq I] {X : Type} [MeasurableSpace X]
    {ν : I → Measure X} [∀ i, SigmaFinite (ν i)]
    {s t : Finset I} {p : I → X} {f g : (I → X) → ℝ≥0∞} {b c : ℝ≥0∞}
    {K : Finset J} {box : J → I → Set X} {cost : I → ℝ≥0∞}
    (m : ∀ j i, MeasurableSet (box j i)) (bound : ∀ j, ∀ i ∈ t, ν i (box j i) ≤ cost i)

def region (K : Finset J) (box : J → I → Set X) (t : Finset I) :=
  ⋃ j ∈ K, (t : Set I).pi (box j)

include m in
omit [DecidableEq I] in
lemma measurable (K : Finset J) (t : Finset I) : MeasurableSet (region K box t) :=
  Finset.measurableSet_biUnion K fun j _ =>
    MeasurableSet.pi t.countable_toSet (fun i _ => m j i)

include m bound in
lemma footprint (K : Finset J) (p : I → X) :
    lmarginal ν t ((region K box t).indicator (fun _ => (1:ℝ≥0∞))) p ≤
      K.card * ∏ i ∈ t, cost i := by
  have l : Measurable (updateFinset p t) := measurable_updateFinset
  unfold lmarginal
  simp only [←Set.indicator_comp_right]
  refine le_trans (lintegral_indicator_one ((measurable m K t).preimage l)).le ?_
  have sub : updateFinset p t ⁻¹' region K box t ⊆
      ⋃ j ∈ K, univ.pi (fun i : t => box j i) := by
    intro x hx
    obtain ⟨j,h,u⟩ := mem_iUnion₂.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨j,h,?_⟩
    intro i _
    have e := u i.val i.property
    simpa only [updateFinset_def,dite_eq_left i.property] using e
  refine (measure_mono sub).trans ((measure_biUnion_finset_le K
    (fun j => univ.pi (fun i : t => box j i))).trans ?_)
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  rw [Measure.pi_pi,← Finset.prod_attach t]
  exact Finset.prod_le_prod fun i _ => bound j i i.property

include m in
theorem restrict (a : s ⊆ t) (mf : Measurable f)
    (bnd : ∀ j, ∀ i ∈ t \ s, ν i (box j i) ≤ cost i)
    (hit : ∀ y, f y ≠ 0 → y ∈ region K box (t \ s))
    (h : ∀ q, equal t p q → lmarginal ν s f q ≤ b) :
    lmarginal ν t f p ≤ b * (K.card * ∏ i ∈ t \ s, cost i) := by
  refine le_trans (Restriction.margin a mf
    (measurable_const.indicator (measurable m K (t \ s))) ?_)
    (mul_le_mul_right (footprint m bnd K p) b)
  intro q eq
  by_cases r : q ∈ region K box (t \ s)
  · rw [indicator_of_mem r,mul_one]
    exact h q eq
  rw [indicator_of_notMem r,mul_zero]
  unfold lmarginal
  have z (y) : f (updateFinset q s y) = 0 := by
    by_contra e
    obtain ⟨j,m,w⟩ := mem_iUnion₂.mp (hit _ e)
    apply r
    refine mem_iUnion₂.mpr ⟨j,m,?_⟩
    intro i v
    have e := w i v
    have d := (Finset.mem_sdiff.mp v).2
    simpa only [updateFinset_def,dite_eq_right d] using e
  simp only [z,lintegral_zero,le_refl]

end
end CoulombR12.Stamped
