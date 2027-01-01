import CoulombR12.Exceptional.Tail

/-! The precise shell scale and the tail integral outside the N^(−1/4) window. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TargetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left)
variable {T R M N Q p c d a b r q h k L ε A : ℝ}
  {f : R3 →L[ℝ] ℝ} {B B' X X' P : R3 →L[ℝ] R3} {j v j' u w w' g x y : R3}
set_option synthInstance.maxSize 8192

lemma shell (np : 0 < N) (rp : 0 < R) (C : ℝ) :
    let Q := (N*R)^(-(1/2):ℝ)
    C / (N*R^2) * (R/Q) = C * (N*R)^(-(1/2):ℝ) := by
  let Q := (N*R)^(-(1/2):ℝ)
  have qp : 0 < Q := by unfold Q;positivity
  have e : N*R*Q^2 = 1 := by
    unfold Q
    rw [sq,←Real.rpow_add (by positivity),show (-(1/2)+ -(1/2):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ (by positivity)]
  change C / (N*R^2) * (R/Q) = C*Q
  rw [div_mul_div_comm,div_eq_iff (by positivity)]
  linear_combination -C*R*e

theorem tail_integral (np : 0 < N) (qp : 0 < Q) (C : ℝ) :
    C/(N*Q^2) * (∫ z : ℝ in Ioi (N^(-(1/4):ℝ)), z^(-2:ℝ)) =
      C*N^(-(3/4):ℝ) / Q^2 := by
  have v : 0 < N^(-(1/4):ℝ) := by positivity
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) v,
    show (-2+1:ℝ) = -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg np.le,inv_inv]
  have e : N*N^(-(3/4):ℝ) = N^(1/4:ℝ) := by
    calc
      _ = N^(1:ℝ)*N^(-(3/4):ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add np]; norm_num
  rw [←e]
  field_simp

theorem tail_small {β C : ℝ} (_cn : 0 ≤ C) (kp : 0 < k) (hp : β < 1/4)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q, k*N^(-β) ≤ Q →
      C*N^(-(3/4):ℝ)/Q^2 ≤ ε*N^(-(1/4):ℝ) := by
  have hp' : 0 < 1/2 - 2*β := by linarith
  have m := ((tendsto_rpow_neg_atTop hp').const_mul C).eventually
    (gt_mem_nhds (show C*0 < ε*k^2 by rw [mul_zero];positivity))
  filter_upwards [m,eventually_gt_atTop 0] with N e n Q h
  have b : C*N^(-(1/2 - 2*β):ℝ) < ε*k^2 := e
  have kp' : 0 < k*N^(-β) := by positivity
  have qp := kp'.trans_le h
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kp'.le h 2) (by positivity))
  have z := mul_le_mul_of_nonneg_right b.le (Real.rpow_nonneg n.le (-(1/4)+(-β + -β)))
  rw [mul_assoc C,←Real.rpow_add n,show (-(1/2 - 2*β)+(-(1/4)+(-β + -β)):ℝ) =
    -(3/4) by ring,Real.rpow_add n,Real.rpow_add n] at z
  exact z.trans_eq (by ring)

end
end CoulombR12.TargetDetails
