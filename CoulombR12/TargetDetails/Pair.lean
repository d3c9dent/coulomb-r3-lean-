import CoulombR12.TargetDetails.Plane

/-! The projected velocity block and both projected launch columns at the same instant, with exponent 0.39 − κ. -/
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

lemma small_column (pp : 0 < p) (pj : p^(0.001:ℝ) ≤ ‖j‖)
    (h : ‖minor (func j) j y‖ ≤ A*p^(0.39:ℝ)) :
    ‖plane j y‖ ≤ A*p^(0.389:ℝ) := by
  have jp := (Real.rpow_pos_of_pos pp _).trans_le pj
  rw [plane_minor jp,norm_smul,Real.norm_eq_abs,abs_of_pos jp] at h
  have e := (mul_le_mul_of_nonneg_right pj (norm_nonneg _)).trans h
  have eq : (A*p^(0.39:ℝ))/p^(0.001:ℝ) = A*p^(0.389:ℝ) := by
    rw [mul_div_assoc,←Real.rpow_sub pp]
    norm_num
  exact ((le_div_iff₀' (by positivity)).mpr e).trans_eq eq

lemma block_norm (pp : 0 < p) (pu : p ≤ 1) (pj : p^(0.001:ℝ) ≤ ‖j‖)
    (a : Flat B v j (p^(0.42:ℝ))) : ‖(plane j).comp B‖ ≤ 3*p^(0.389:ℝ) := by
  have jp := (Real.rpow_pos_of_pos pp _).trans_le pj
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply extend_axis
  intro i
  have b : ‖minor (func j) j (B (axis i))‖ ≤ 1*p^(0.39:ℝ) := by
    rw [one_mul]
    exact ((a _ (func_norm jp)).1 i).trans
      (Real.rpow_le_rpow_of_exponent_ge pp pu (by norm_num))
  simpa only [one_mul,ContinuousLinearMap.comp_apply] using small_column pp pj b

theorem projected (ln : 0 ≤ L) (pp : 0 < p) (pu : p ≤ 1)
    (pj : p^(0.001:ℝ) ≤ ‖j‖) (hg : ‖g‖ ≤ L) (hj : ‖j'‖ ≤ L) (hw : ‖X w'‖ ≤ L)
    (a : Flat B (X w - B g) j (p^(0.42:ℝ)))
    (b : Flat B' (X' w' - B' g) j' (p^(0.42:ℝ)))
    (d : dist j j' ≤ L*p^(0.39:ℝ)) (e : dist (X w') (X' w') ≤ L*p^(0.39:ℝ)) :
    ‖(plane j).comp B‖ + ‖plane j (X w)‖ + ‖plane j (X w')‖ ≤
      (3+3*loss L)*p^(0.39 - 0.001:ℝ) := by
  have jp := (Real.rpow_pos_of_pos pp _).trans_le pj
  obtain ⟨h,k⟩ := Rectangular.project_pair ln pp pu (func_norm jp) hg hj hw a b d e
  have z := small_column pp pj h
  have u := small_column pp pj k
  rw [map_sub,map_sub] at u
  have f := norm_sub_le (plane j (X w)) (plane j (X w) - plane j (X w'))
  rw [sub_sub_cancel] at f
  rw [show (0.39 - 0.001:ℝ) = 0.389 by norm_num]
  linarith only [z,u,f,block_norm pp pu pj a]

end
end CoulombR12.TargetDetails
