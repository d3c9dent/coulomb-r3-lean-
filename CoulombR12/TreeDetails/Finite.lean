import CoulombR12.TreeDetails.Class
import CoulombR12.TreeDetails.Series

/-! Domination of every finite three-layer sum by the same exponential, with the empty core removed. -/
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

lemma finite_exp (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ S, x^n/n.factorial ≤ Real.exp x :=
  ((Real.summable_pow_div_factorial x).sum_le_tsum S
    (fun n _ => by positivity)).trans_eq (single x)

lemma outer (S : Finset ℕ) {C : ℝ} (c : 0 ≤ C) (hz : 0 ≤ z) (h j : ℕ) :
    (∑ l ∈ S, term C z h j l) ≤
      (4*C*z)^h/h.factorial * ((z*Real.exp z*h)^j / j.factorial) := by
  have f (l : ℕ) : term C z h j l =
      ((4*C*z)^h/h.factorial * ((z*h)^j/j.factorial)) * ((z*j)^l/l.factorial) := by
    unfold term
    ring
  simp_rw [f]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (finite_exp S (by positivity : 0 ≤ z*j))
    (by positivity : 0 ≤ (4*C*z)^h/h.factorial * ((z*h)^j/j.factorial))).trans (le_of_eq ?_)
  rw [mul_comm z (j:ℝ),Real.exp_natCast_mul]
  simp only [mul_pow]
  ring

lemma double (S : Finset ℕ) {C : ℝ} (c : 0 ≤ C) (hz : 0 ≤ z) (h : ℕ) :
    (∑ j ∈ S, ∑ l ∈ S, term C z h j l) ≤ (value C z)^h / h.factorial := by
  refine (Finset.sum_le_sum (fun j _ => outer S c hz h j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (finite_exp S (by positivity : 0 ≤ z*Real.exp z*h))
    (by positivity : 0 ≤ (4*C*z)^h/h.factorial)).trans (le_of_eq ?_)
  rw [mul_comm _ (h:ℝ),Real.exp_natCast_mul,value,mul_pow]
  ring

lemma finite (S : Finset ℕ) (mem : 0 ∈ S) {C : ℝ} (c : 0 ≤ C) (hz : 0 ≤ z) :
    (∑ h ∈ S, ∑ j ∈ S, ∑ l ∈ S, if 1 ≤ h then term C z h j l else 0) ≤
      Real.exp (value C z) - 1 := by
  apply le_sub_iff_add_le.mpr
  refine le_trans ?_ (finite_exp S (by unfold value; positivity : 0 ≤ value C z))
  rw [← Finset.sum_erase_add _ _ mem,← Finset.sum_erase_add S (fun h : ℕ =>
    value C z ^ h / h.factorial) mem]
  simp only [show ¬(1:ℕ) ≤ 0 by omega,ite_false,Finset.sum_const_zero,add_zero,
    pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  refine add_le_add (Finset.sum_le_sum (fun h m => ?_)) le_rfl
  have a : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp m).1
  simp only [a,ite_true]
  exact double S c hz h

end
end CoulombR12.TreeDetails
