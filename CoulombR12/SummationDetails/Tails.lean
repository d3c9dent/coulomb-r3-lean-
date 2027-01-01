import CoulombR12.TreeDetails.TreeSeries
import CoulombR3.Section3.CountTotal

/-! A single tilted moment with the explicit R12 coefficient pays the tail for every power P. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SummationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open TreeDetails
variable {N m n : ℕ} {U z D C M x b P κ τ : ℝ} {I : ℕ → ℝ} {S : Finset ℕ}
set_option synthInstance.maxSize 8192

def price (U z : ℝ) := Real.exp (value (constant U) z) - 1

lemma price_nn (u : 0 ≤ U) (hz : 0 ≤ z) : 0 ≤ price U z := by
  have := constant_pos u
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by unfold value; positivity))

theorem weighted (paid : Pays N m C U M I S) (hm : 0 < m) (hc : 0 ≤ C)
    (hS : ∀ n ∈ S, n ≤ 101*m) (u : 0 ≤ U) (hz : 0 ≤ z) :
    (∑ n ∈ S, z^n * I n) ≤ price U (z*C) * (N:ℝ)^M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tree_series S hm hS u (mul_nonneg hz hc))
    (by positivity : 0 ≤ (N:ℝ)^M))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  refine (mul_le_mul_of_nonneg_left (paid n hn) (pow_nonneg hz n)).trans (le_of_eq ?_)
  rw [mul_pow]
  ring

def tilt (M P κ : ℝ) := Real.exp ((|M+P|+1)*2/κ)

lemma large (M P : ℝ) (hk : 0 < κ) :
    1 < tilt M P κ ∧ M+P < (κ/2)*Real.log (tilt M P κ) := by
  unfold tilt
  refine ⟨Real.one_lt_exp_iff.mpr (by positivity),?_⟩
  rw [Real.log_exp,show κ/2 * ((|M+P|+1)*2/κ) = |M+P| + 1 by field_simp]
  linarith [le_abs_self (M+P)]

theorem tail (paid : Pays N m C U M I S) (hN : 0 < N) (hm : 0 < m)
    (hc : 0 ≤ C) (hS : ∀ n ∈ S, n ≤ 101*m) (u : 0 ≤ U)
    (nn : ∀ n ∈ S, 0 ≤ I n) (hk : 0 < κ) (P : ℝ) :
    ∑ n ∈ S.filter (fun n : ℕ => κ * Real.log N / 2 ≤ (n : ℝ)), I n ≤
      price U (tilt M P κ * C) * (N:ℝ)^(-P) := by
  obtain ⟨hz,e⟩ := large M P hk
  exact bigtreetail_bound S _ I hz (by positivity) (Finset.filter_subset _ _)
    nn (weighted paid hm hc hS u (zero_lt_one.trans hz).le)
    (fun _ hn => (Finset.mem_filter.mp hn).2) e.le (Real.log_nonneg (by exact_mod_cast hN))

end
end CoulombR12.SummationDetails
