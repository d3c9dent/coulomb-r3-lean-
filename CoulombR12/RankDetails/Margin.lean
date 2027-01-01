import CoulombR12.RankDetails.Deficit

/-! A common strict gain over all integer deletion lists, indexed before the ambient graph is chosen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

/-- A finite family of strictly positive values has a common positive lower
bound, with the empty subfamily allowed. -/
lemma margin {ι : Type*} [Finite ι] (cost : ι → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 < cost i → e ≤ cost i := by
  let : Fintype ι := Fintype.ofFinite ι
  let s := Finset.univ.filter fun i => 0 < cost i
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s cost hs
    exact ⟨_,(Finset.mem_filter.mp hi).2, fun j hj =>
      hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  · exact ⟨1,one_pos,fun i hi =>
      (hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim⟩

abbrev Code (R : ℕ) :=
  Fin (R+1) × (Σ p : Fin (3*R+1), Fin (p.val+1) → Fin (R+1))

def cost (c : Code R) : ℝ :=
  ((∑ i, cube c.1.val (c.2.2 i).val)-c.2.1.val)/(2*(c.2.1.val:ℝ))

theorem gap (R : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (p g : ℕ) (j : Fin (p+1) → ℕ),
      0 < p → p ≤ 3*R → g ≤ R → (∀ i, j i ≤ g) →
      (∑ i, (1 - cube g (j i))) < 1 →
      (1+2*e)*p ≤ ∑ i, cube g (j i) := by
  obtain ⟨e,he,h⟩ := margin (cost (R:=R))
  refine ⟨e,he,?_⟩
  intro p g j hp hR hg hj hd
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at hd
  have a : 0 < (∑ i, cube g (j i)) - p := by linarith
  let c : Code R :=
    (⟨g, Nat.lt_succ_of_le hg⟩, ⟨⟨p,Nat.lt_succ_of_le hR⟩,fun i =>
       ⟨j i,Nat.lt_succ_of_le ((hj i).trans hg)⟩⟩)
  have hp' : (0:ℝ) < 2*p := by positivity
  have z : e ≤ ((∑ i, cube g (j i))-p)/(2*(p:ℝ)) := h c (div_pos a hp')
  linarith only [(le_div_iff₀ hp').mp z]

end
end CoulombR12.RankDetails
