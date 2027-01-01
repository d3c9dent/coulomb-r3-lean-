import CoulombR12.TreeDetails.Terminal

/-! At most two signs for a prescribed magnitude, including zero. Sum over all remaining budgets. -/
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

lemma two (i : Fin m) (l k : ℕ) :
    (∑ j : Fin m, if Nat.dist j.val i.val + l = k then (1:ℝ) else 0) ≤ 2 := by
  rw [Finset.sum_boole]
  let u := Finset.univ.filter (fun j : Fin m => Nat.dist j.val i.val + l = k)
  have c : u.card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin m => decide (j.val ≤ i.val))
    · exact fun _ _ => Finset.mem_univ _
    intro a ha b hb eq
    have x := (Finset.mem_filter.mp ha).2
    have y := (Finset.mem_filter.mp hb).2
    have e : a.val ≤ i.val ↔ b.val ≤ i.val := by simpa only [decide_eq_decide] using eq
    apply Fin.ext
    unfold Nat.dist at x y
    omega
  simpa [u] using (Nat.cast_le (α:=ℝ)).mpr c

def one (s k : ℕ) : ℝ := if s ≤ k then 1 else 0

lemma one_nn (s k : ℕ) : 0 ≤ one s k := by
  unfold one
  split <;> norm_num

lemma split_one (s t k : ℕ) :
    one (s+t) k ≤ ∑ l ∈ Finset.range (k+1),
      (if s+l=k then (1:ℝ) else 0)*one t l := by
  have nn (l : ℕ) (_ : l ∈ Finset.range (k+1)) :
      0 ≤ (if s+l=k then (1:ℝ) else 0)*one t l :=
    mul_nonneg (by split <;> norm_num) (one_nn ..)
  by_cases h : s+t ≤ k
  · refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_range.mpr
      (show k-s < k+1 by omega)))
    simp [one,h,show s+(k-s)=k by omega,show t ≤ k-s by omega]
  simpa [one,h] using Finset.sum_nonneg nn

theorem choices (i : Fin m) (t k : ℕ) :
    (∑ j : Fin m, one (Nat.dist j.val i.val + t) k) ≤
      2 * ∑ l ∈ Finset.range (k+1), one t l := by
  refine (Finset.sum_le_sum (fun j _ => split_one (Nat.dist j.val i.val) t k)).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (two i l k) (one_nn ..)

end
end CoulombR12.TreeDetails
