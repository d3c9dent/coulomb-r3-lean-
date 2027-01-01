import CoulombR12.Initial.Free
import CoulombR12.Fan.Scales

/-! The two speed ranges of a forecast edge and the separated-hit cost. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Initial (ud regularity)

lemma lag_cost (C b : ℝ) (np : 0 < N) :
    C * (b*N^ud)^2 * N^(-regularity) = C * b^2 * N^(2*ud-regularity) := by
  rw [sub_eq_add_neg,Real.rpow_add np,mul_comm 2 ud,Real.rpow_mul np.le,Real.rpow_two]
  ring

lemma low_speed (C b : ℝ) (pq : 0 < Q) :
    C * (b / Real.sqrt Q)^2 * Q^4 = C * b^2 * Q^3 := by
  rw [div_pow,Real.sq_sqrt pq.le]
  field_simp

lemma high_speed (C b u : ℝ) (pq : 0 < Q) :
    C * (b / Real.sqrt Q)^2 * Q * u = C * b^2 * u := by
  rw [div_pow,Real.sq_sqrt pq.le]
  field_simp

theorem mark_cost (np : 0 < N) (cn : 0 ≤ C) (pq : 0 < Q) (b : ℝ)
    (lo : Q ≤ N^(-ud) → x ≤ C * (b/Real.sqrt Q)^2 * Q^4)
    (hi : N^(-ud) < Q → x ≤ C * (b/Real.sqrt Q)^2 * Q * N^(-regularity)) :
    x ≤ C*b^2 * (N^(-3*ud) + N^(-regularity)) := by
  rcases le_or_gt Q (N^(-ud)) with l|r
  · refine (lo l).trans ?_
    rw [low_speed C b pq,show -3*ud = -ud * (3:ℕ) by norm_num;ring,
      Real.rpow_mul_natCast np.le]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ pq.le l 3).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  · refine (hi r).trans ?_
    rw [high_speed C b _ pq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end
end CoulombR12.PathDetails
