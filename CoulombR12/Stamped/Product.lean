import CoulombR12.MixedPins.Charges

/-! Count each missing bin gain once and retain the saving of every exterior mark. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


variable {I : Type} [Fintype I] [DecidableEq I] {D S G : Finset I}
    {tag : I → Prop} [DecidablePred tag] {weak pay B M : ℝ≥0∞} {f : I → ℝ≥0∞}

def count (S : Finset I) (tag : I → Prop) [DecidablePred tag] := (S.filter tag).card

lemma all_prod (t : Finset I) (f : I → ℝ≥0∞) :
    (∏ i, if i ∈ t then f i else 1) = ∏ i ∈ t, f i := by
  rw [←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

omit [Fintype I] [DecidableEq I] in
lemma assign (S : Finset I) (tag : I → Prop) [DecidablePred tag] (pay weak : ℝ≥0∞) :
    (∏ i ∈ S, MixedPins.test tag pay weak i) =
      pay ^ count S tag * ∏ i ∈ S, if tag i then 1 else weak := by
  unfold count
  rw [←Finset.prod_const,Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold MixedPins.test
  split <;> simp

lemma charges (hp : 1 ≤ B) (hm : 1 ≤ M) (hf : M ≠ ⊤)
    (s : weak ≤ M⁻¹ * B)
    (d : ∀ i ∈ Dᶜ \ S, f i ≤ if i ∈ G then B else M⁻¹ * B) :
    (∏ i ∈ S, MixedPins.test tag pay weak i) * (∏ i ∈ Dᶜ \ S, f i) ≤
      pay ^ count S tag * (M⁻¹ * B) ^ Fintype.card I * M ^ (D.card + count S tag + G.card) := by
  have mn := (zero_lt_one.trans_le hm).ne'
  have eq : M⁻¹ * B * M = B := by rw [mul_right_comm, ENNReal.inv_mul_cancel mn hf, one_mul]
  rw [assign,mul_assoc,mul_assoc (pay ^ count S tag)]
  refine mul_le_mul_right ?_ _
  let R := D ∪ S.filter tag ∪ G
  have h : R.card ≤ D.card + count S tag + G.card := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  refine le_trans ?_ (mul_le_mul_right (pow_le_pow_right' hm h) _)
  rw [←all_prod S (fun i => if tag i then 1 else weak),←all_prod _ f,
    ←Finset.prod_const (s:=R),←all_prod R (fun _ => M),←Finset.card_univ,
    ←Finset.prod_const,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  have main : M⁻¹ * B ≤ M⁻¹ * B * (if i ∈ R then M else 1) :=
    le_mul_of_one_le_right' (by split <;> first | exact hm | exact le_rfl)
  by_cases a : i ∈ S
  · have z : i ∉ Dᶜ \ S := fun t => (Finset.mem_sdiff.mp t).2 a
    rw [ite_eq_left a,ite_eq_right z,mul_one]
    split
    next p =>
      have e : i ∈ R := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨a,p⟩))
      rw [ite_eq_left e,eq]; exact hp
    exact s.trans main
  rw [ite_eq_right a,one_mul]
  split
  next p =>
    apply (d i p).trans
    split
    next g =>
      rw [ite_eq_left (show i ∈ R from Finset.mem_union_right _ g),eq]
    exact main
  next p =>
    have e : i ∈ D := by
      by_contra h
      exact p (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr h,a⟩)
    have m : i ∈ R := Finset.mem_union_left _ (Finset.mem_union_left _ e)
    rw [ite_eq_left m,eq]; exact hp

end
end CoulombR12.Stamped
