import CoulombR12.Rectangular.Projection
import CoulombR12.ProjectionLower.Ellipt

/-! Orthogonal projection onto the plane through the origin perpendicular to the final column. -/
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

def unit (j : R3) := ‖j‖⁻¹ • j

def func (j : R3) := InnerProductSpace.toDual ℝ R3 (unit j)

def plane (j : R3) := ContinuousLinearMap.id ℝ R3 - (func j).smulRight (unit j)

lemma unit_norm (p : 0 < ‖j‖) : ‖unit j‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ p.ne']

lemma func_norm (p : 0 < ‖j‖) : ‖func j‖ ≤ 1 := by
  rw [func,LinearIsometryEquiv.norm_map,unit_norm p]

lemma func_eq (j x : R3) : func j x = ⟪unit j,x⟫ :=
  InnerProductSpace.toDual_apply_apply ..

lemma func_val (p : 0 < ‖j‖) : func j j = ‖j‖ := by
  rw [func_eq,unit,real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,
    inv_mul_cancel₀ p.ne',one_mul]

lemma plane_apply (j x : R3) : plane j x = x - ⟪unit j,x⟫ • unit j := by
  rw [←func_eq]
  rfl

lemma plane_perp (p : 0 < ‖j‖) (x : R3) : ⟪unit j,plane j x⟫ = 0 := by
  rw [plane_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm p]
  ring

lemma plane_idem (p : 0 < ‖j‖) (x : R3) : plane j (plane j x) = plane j x := by
  rw [plane_apply,plane_perp p,zero_smul,sub_zero]

lemma plane_self (j : R3) : adjoint (plane j) = plane j := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,plane_apply,plane_apply,inner_sub_right,inner_sub_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm (x:=x) (y:=unit j),mul_comm]

lemma plane_minor (p : 0 < ‖j‖) (x : R3) : minor (func j) j x = ‖j‖ • plane j x := by
  rw [minor_apply,func_val p,plane_apply,func_eq,smul_sub,smul_comm ‖j‖ _ (unit j)]
  have e : ‖j‖ • unit j = j := by rw [unit,smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  rw [e]

end
end CoulombR12.TargetDetails
