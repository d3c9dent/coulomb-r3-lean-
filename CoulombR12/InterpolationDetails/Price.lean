import CoulombR12.WordDetails.Minimum

/-! The explicit one-seventh interpolation prior to clipping the weak edge. -/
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

/-- Interpolate the two bounds on J² using weights 5/7 and 2/7.
All powers of the logarithmic majorant are retained. -/
theorem interpolate (q : 0 < Q) (w : 0 < W) (h : 0 < H) (p : 0 ≤ X)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity)
  have t := mul_le_mul (pow_le_pow_left₀ p one 5) (pow_le_pow_left₀ p two 2)
    (sq_nonneg _) (by positivity)
  rw [←pow_add,mul_pow (H^2),Real.sq_sqrt (by positivity)] at t
  refine t.trans_eq ?_
  rw [mul_pow (H^(24/7:ℝ)*W),mul_pow (H^(24/7:ℝ)),←Real.rpow_mul_natCast h.le,
    ←Real.rpow_mul_natCast (by positivity : 0 ≤ W*Q^4)]
  rw [show (24/7:ℝ)*(↑(7:ℕ)) = ↑(24:ℕ) by norm_num,Real.rpow_natCast,
      show -(1/7:ℝ)*(↑(7:ℕ)) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

theorem starting (np : 0 < N) (q : 0 < Q) (w : 0 < W) (h : 0 < H)
    (initial : 1 ≤ H*N*W*Q^4) :
    H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ≤ H^(25/7:ℝ)*N^(1/7:ℝ)*W := by
  have j : (W*Q^4)⁻¹ ≤ H*N := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact initial.trans_eq (by ring)
  rw [Real.rpow_neg (by positivity : 0 ≤ W*Q^4),← Real.inv_rpow (by positivity : 0 ≤ W*Q^4)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) j
    (by norm_num : (0:ℝ) ≤ 1/7)) (by positivity : 0 ≤ H^(24/7:ℝ)*W)).trans_eq ?_
  rw [Real.mul_rpow h.le np.le,show (25/7:ℝ) = 24/7+1/7 by norm_num,Real.rpow_add h]
  ring

theorem price (np : 0 < N) (q : 0 < Q) (w : 0 < W) (h : 0 < H) (p : 0 ≤ X)
    (initial : 1 ≤ H*N*W*Q^4)
    (one : X ≤ H^4*(W/Q)) (two : X ≤ H^2*Real.sqrt (Q*W)) :
    X ≤ H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ∧
    H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ≤ H^(25/7:ℝ)*N^(1/7:ℝ)*W :=
  ⟨interpolate q w h p one two,starting np q w h initial⟩

end
end CoulombR12.InterpolationDetails
