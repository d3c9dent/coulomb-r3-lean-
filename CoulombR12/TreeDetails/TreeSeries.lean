import CoulombR12.TreeDetails.Finite
import CoulombR12.TreeDetails.Coefficient

/-! Size summation with the explicit exponential from the three-layer expansion. -/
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

theorem reorder (S A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ S, ∑ h ∈ A, ∑ j ∈ A, ∑ l ∈ A, f n h j l) =
    ∑ h ∈ A, ∑ j ∈ A, ∑ l ∈ A, ∑ n ∈ S, f n h j l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma project (S : Finset ℕ) (h j l : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ S, if 1 ≤ h ∧ h+j+l = n then x else 0) ≤ if 1 ≤ h then x else 0 := by
  by_cases a : 1 ≤ h
  · simp only [a,true_and,ite_true,Finset.sum_ite_eq]
    split <;> first | exact hx | exact le_rfl
  simp [a]

theorem tree_series (S : Finset ℕ) (hm : 0 < m) (hn : ∀ n ∈ S, n ≤ 101*m)
    (u : 0 ≤ U) (hz : 0 ≤ z) :
    (∑ n ∈ S, z^n/n.factorial * sizeMass m n U) ≤
      Real.exp (4*constant U*z*Real.exp (z*Real.exp z)) - 1 := by
  let A := Finset.range (101*m+1)
  refine (Finset.sum_le_sum (fun n q => fixed_size hm (hn n q) (hn n q) u hz)).trans ?_
  refine le_trans ?_ (finite A (by simp [A]) (constant_pos u).le hz)
  rw [reorder]
  exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun l _ => project S h j l _ (term_nn u hz h j l)

end
end CoulombR12.TreeDetails
