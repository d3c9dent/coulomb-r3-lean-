import CoulombR12.InterpolationDetails.Initial

/-! When the boost is active keep the exact minimum and maximum. Beyond the scale split one bound suffices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

lemma clip (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W) (h : 1 ≤ H)
    (a₀ : 10*a ≤ ζ/4) (low : Q ≤ N^(-ζ/4)) (eq : M = ceiling N Q)
    (initial : 1 ≤ H*N*W*Q^4)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^4*min (M*W) (max Q W) ∧ min (M*W) (max Q W) ≤ boost N (toll N Q ξ a) M W := by
  have np := one_pos.trans_le n
  have hp := one_pos.trans_le h
  have f : Q ≤ N^(-toll N Q ξ a) := by
    unfold toll
    split
    · assumption
    exact low.trans (Real.rpow_le_rpow_of_exponent_le n (by linarith))
  constructor
  · rw [eq,mul_min_of_nonneg _ _ (by positivity : 0 ≤ H^4)]
    refine le_min (ceiling_cost np q w h (fun _ => initial) one two) ?_
    refine two.trans (mul_le_mul (pow_le_pow_right₀ h (by decide : 2 ≤ 4)) ?_
      (Real.sqrt_nonneg _) (by positivity))
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    exact ⟨w.trans (le_max_right ..),mul_le_mul (le_max_left ..) (le_max_right ..) w (by positivity)⟩
  · unfold boost
    rw [max_min_distrib_left,max_comm W, min_comm (M*W)]
    exact min_le_min (max_le_max f le_rfl) (le_max_right ..)

lemma coarse (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W)
    (large : N^(-ζ/4) < Q) (one : X ≤ H^4*(W/Q)) :
    X ≤ H^4*(N^(ζ/4)*W) := by
  have np := one_pos.trans_le n
  have j : Q⁻¹ ≤ N^(ζ/4) := by
    rw [inv_le_comm₀ q (Real.rpow_pos_of_pos np _),←Real.rpow_neg np.le,←neg_div]
    exact large.le
  rw [div_eq_inv_mul] at one
  exact one.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j w) (by positivity))

end
end CoulombR12.InterpolationDetails
