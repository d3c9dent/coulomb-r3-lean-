import CoulombR12.TreeDetails.Peel

/-! The finite stars-and-bars bound with the original number of comparisons. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

lemma hockey (k r : ℕ) :
    ∑ i ∈ Finset.range (k+1), ((i+r).choose r:ℝ) = ((k+r+1).choose (r+1):ℝ) := by
  exact_mod_cast Nat.sum_range_add_choose k r

theorem stars (tr : D.IsTree) (hm : 0 < m) (S : Finset V) (hs : S ⊆ comparisons D) (k : ℕ) :
    count D m S k ≤ (2/(m:ℝ)) ^ S.card * ((k+S.card).choose S.card:ℝ) *
      Fintype.card (Tags D m) := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [count,hit,one]
  obtain ⟨x,hx,u,v,hu,uv,eq⟩ := terminal_pair tr hs ne
  have c := Finset.card_erase_add_one hx
  let Y := S.erase x
  have sub : Y ⊆ comparisons D := (Finset.erase_subset _ _).trans hs
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  apply le_of_mul_le_mul_left _ mp
  refine (peel hm hx hu uv eq k).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => ih Y (Finset.erase_ssubset hx) sub i)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have cr : S.card = Y.card+1 := c.symm
  rw [← Finset.sum_mul,← Finset.mul_sum,hockey,cr,pow_succ,←Nat.add_assoc k]
  apply le_of_eq
  field_simp

end
end CoulombR12.TreeDetails
