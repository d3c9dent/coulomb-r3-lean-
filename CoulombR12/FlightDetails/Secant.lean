import CoulombR12.Classical.Window
import CoulombR3.Section3.OrbitSecant

/-! Two elementary identities for the Coulomb secant, its continuous dependence, and the exact first derivative on the diagonal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.InitialWindow (kernel_derivative)

def normal (x : R3) := ‖x‖⁻¹ • x

lemma vector_rule (hx : x ≠ 0) (hy : y ≠ 0) :
    (‖x‖*‖y‖) • (coulombK x - coulombK y) =
      normal x - normal y - (‖x‖-‖y‖) • (‖x‖⁻¹ • normal x + ‖y‖⁻¹ • normal y) := by
  have a := norm_pos_iff.mpr hx
  have b := norm_pos_iff.mpr hy
  have i : ‖x‖*‖y‖*(‖x‖^3)⁻¹ = ‖x‖⁻¹ - (‖x‖-‖y‖)*(‖x‖⁻¹*‖x‖⁻¹) := by
    field_simp
    ring
  have j : ‖x‖*‖y‖*(‖y‖^3)⁻¹ = ‖y‖⁻¹ + (‖x‖-‖y‖)*(‖y‖⁻¹*‖y‖⁻¹) := by
    field_simp
    ring
  simp only [coulombK,normal,smul_sub,smul_add,smul_smul]
  rw [i,j]
  module

lemma normal_rule (hx : x ≠ 0) (hy : y ≠ 0) :
    (‖x‖+‖y‖) • (normal x-normal y) =
      (2:ℝ) • (x-y) - (‖x‖-‖y‖) • (normal x+normal y) := by
  have i : ‖x‖ • normal x = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  have j : ‖y‖ • normal y = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
  simp only [smul_sub,smul_add,add_smul,sub_smul,i,j]
  module

theorem diagonal (N : ℝ) (hx : x ≠ 0) : secantMat N x x = N⁻¹ • fderiv ℝ coulombK x := by
  have p := norm_pos_iff.mpr hx
  apply ContinuousLinearMap.ext
  intro v
  have d : (‖x‖+‖x‖)⁻¹ • (x+x) = ‖x‖⁻¹ • x := by
    rw [← two_smul ℝ x,smul_smul]
    congr 1
    field_simp
    ring
  have r : 2 / (‖x‖+‖x‖) = ‖x‖⁻¹ := by field_simp; ring
  have i : (‖x‖+‖x‖)⁻¹ • (‖x‖⁻¹ • x + ‖x‖⁻¹ • x) = ‖x‖⁻¹ • ‖x‖⁻¹ • x := by
    rw [← two_smul ℝ (‖x‖⁻¹ • x),smul_smul (‖x‖+‖x‖)⁻¹,←div_eq_inv_mul,r]
  simp only [secantMat,smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,kernel_derivative hx,r,d,i,
    real_inner_smul_left]
  rw [←add_smul,←add_smul,smul_sub,smul_sub]
  simp only [smul_sub,smul_smul,mul_inv_rev]
  congr 2 <;> field_simp
  ring

theorem secant_cont (N : ℝ) (hn : 0 < N) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ContinuousAt (fun p : R3 × R3 => secantMat N p.1 p.2) (x,y) := by
  rw [continuousAt_clm_apply]
  intro r
  simp only [secantMat,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  fun_prop (disch := first | exact hx.ne' | exact hy.ne' | positivity)

end
end CoulombR12.FlightDetails
