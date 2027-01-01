import CoulombR12.Lag.Physical

/-! The two weak estimates can be interpolated by splitting at exactly the break point of the boost. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

lemma breakpoint (np : 0 < N) (q : 0 < Q) (wp : 0 ≤ W)
    (small : Q ≤ N^(-(1/7:ℝ))) (initial : 1 ≤ H*N*W*Q^4) :
    Real.sqrt (Q*W) ≤ Real.sqrt H * N^(1/7:ℝ) * W := by
  have p : 0 < H := by
    by_contra! h
    have t := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h np.le) wp) (by positivity : 0 ≤ Q^4)
    linarith
  have h : Q^5*N ≤ (N^(1/7:ℝ))^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le small 5) np.le).trans_eq ?_
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast np.le,← Real.rpow_add_one np.ne']
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt p.le]
  calc
    Q*W ≤ Q*W*(H*N*W*Q^4) := le_mul_of_one_le_right (by positivity) initial
    _ = H*(Q^5*N)*W^2 := by ring
    _ ≤ _ := by gcongr

lemma ceiling_cost (np : 0 < N) (q : 0 < Q) (wp : 0 ≤ W) (p : 1 ≤ H)
    (initial : Q ≤ N^(-(1/7:ℝ)) → 1 ≤ H*N*W*Q^4)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^4*(ceiling N Q*W) := by
  have hp := zero_lt_one.trans_le p
  unfold ceiling
  rw [min_mul_of_nonneg _ _ wp,mul_min_of_nonneg _ _ (by positivity : 0 ≤ H^4)]
  refine le_min ?_ (by simpa only [div_eq_inv_mul] using one)
  by_cases h : Q ≤ N^(-(1/7:ℝ))
  · refine two.trans ((mul_le_mul_of_nonneg_left (breakpoint np q wp h (initial h))
      (sq_nonneg _)).trans ?_)
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    have l : Real.sqrt H ≤ H^2 := by
      refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩
      nlinarith [sq_nonneg (H^2-1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans_eq (by ring))
      (by positivity)) wp
  refine one.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_eq_inv_mul]
  rw [Real.rpow_neg np.le] at h
  exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ q (Real.rpow_pos_of_pos np _)).mpr
    (le_of_not_ge h)) wp


end
end CoulombR12.CycleMix
