import CoulombR12.CycleMix.Seventh

/-! The other branch of the minimum in the boost suffices even when the weight multiplier is clipped. -/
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

lemma below (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W) (h : 1 ≤ H)
    (low : Q ≤ N^(-ξ)) (initial : Q ≤ N^(-(1/7:ℝ)) → 1 ≤ H*N*W*Q^4)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^4 * boost N ξ (ceiling N Q) W := by
  have hp := zero_lt_one.trans_le h
  have np := zero_lt_one.trans_le n
  have l := ceiling_cost np q w h initial one two
  have b : X ≤ H^4 * max (N^(-ξ)) W := by
    refine two.trans (mul_le_mul (pow_le_pow_right₀ h (by decide : 2 ≤ 4)) ?_
      (Real.sqrt_nonneg _) (by positivity))
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    exact ⟨w.trans (le_max_right ..),mul_le_mul (low.trans (le_max_left ..)) (le_max_right ..)
      w (by positivity)⟩
  unfold boost
  rw [max_min_distrib_left,max_comm W (N^(-ξ)),mul_min_of_nonneg _ _ (by positivity : 0 ≤ H^4)]
  exact le_min b (l.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))

theorem boosted (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W) (h : 1 ≤ H) (z : 0 < ζ)
    (v : 10*a ≤ ζ/4) (full : Q ≤ N^(-ζ/4) → M = ceiling N Q)
    (initial : Q ≤ N^(-(1/7:ℝ)) → 1 ≤ H*N*W*Q^4)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^4 * (N^ζ * boost N (toll N Q ξ a) M W) := by
  have np := zero_lt_one.trans_le n
  have hp := zero_lt_one.trans_le h
  by_cases u : Q ≤ N^(-ζ/4)
  · have low : Q ≤ N^(-toll N Q ξ a) := by
      unfold toll
      split
      · assumption
      exact u.trans (Real.rpow_le_rpow_of_exponent_le n (by linarith))
    rw [full u]
    refine (below n q w h low initial one two).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_left (w.trans (le_max_left ..)) (Real.one_le_rpow n z.le)
  refine one.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_eq_inv_mul]
  have j : Q⁻¹ ≤ N^ζ := by
    rw [inv_le_comm₀ q (Real.rpow_pos_of_pos np _),← Real.rpow_neg np.le]
    exact (Real.rpow_le_rpow_of_exponent_le n (by linarith : -ζ ≤ -ζ/4)).trans (le_of_not_ge u)
  exact mul_le_mul j (le_max_left ..) w (by positivity)


end
end CoulombR12.CycleMix
