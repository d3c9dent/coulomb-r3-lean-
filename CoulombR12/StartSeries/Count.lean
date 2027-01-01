import CoulombR12.StartSeries.Series

/-! Keep the factor (j+1)^(2R) in the label sum rather than placing a logarithmic cost on every edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StartSeries
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
variable {n k j : ℕ} {C D L : ℝ}
set_option synthInstance.maxSize 8192

lemma codes (j k : ℕ) :
    (2*(((j+1:ℕ):ℝ)+1)^2)^k ≤ 8^k*((j:ℝ)+1)^(2*k) := by
  rw [pow_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem size (n j k : ℕ) (hc : 0 ≤ C) :
    (n.choose (j+1):ℝ) * sizeFee k C (j+1) ≤
      8^k * Real.exp 1 * n * step k (Real.exp 1 * n * C) j := by
  rw [sizeFee,←mul_assoc,←mul_assoc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (choose_tree n (j+1))
    (codes j k) (by positivity) (by positivity)) (by positivity : 0 ≤ C^j)).trans (le_of_eq ?_)
  rw [step,pow_succ,mul_pow (Real.exp 1 * n) C]
  ring

theorem count (n k : ℕ) (hn : 1 ≤ (n:ℝ)) (hc : 0 ≤ C)
    (fit : labelRate k*n*C ≤ 1/2) :
    (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) * sizeFee k C j) ≤
      factor k * n * series k (Real.exp 1 * n * C) := by
  have d : 0 ≤ Real.exp 1 * n * C := by positivity
  have h : 4^k * (Real.exp 1 * n * C) ≤ 1/2 :=
    le_trans (le_of_eq (by unfold labelRate; ring :
      4^k * (Real.exp 1 * n * C) = labelRate k*n*C)) fit
  have e := mul_le_mul hn (bounds d h).1 zero_le_one (by positivity)
  rw [one_mul] at e
  rw [Finset.sum_range_succ']
  have y : (n.choose 0:ℝ)*sizeFee k C 0 = 2^k := by simp [sizeFee]
  rw [y]
  refine (add_le_add (Finset.sum_le_sum (fun j _ => size n j k hc))
    (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^k) e)).trans ?_
  rw [← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((converges d h).sum_le_tsum _ (fun j _ => step_nn d k j)) (by positivity)) le_rfl).trans
    (le_of_eq ?_)
  unfold series factor
  ring

end
end CoulombR12.StartSeries
