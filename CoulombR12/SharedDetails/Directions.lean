import CoulombR12.TargetDetails.Pair
import CoulombR12.Rectangular.Shared

/-! Normalize both nonzero last columns only after measuring the difference at their respective observation times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SharedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns Rectangular
variable {T a b s t r c d R C p q M L D : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T} {l : Launch} {I J : Set ℝ} {K : Set PhasePoint}
  {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site} {A B : Rectangular.Choice}
attribute [local irreducible] Density.move
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

open TargetDetails

lemma rescale (h : 0 < ‖j‖) : ‖j‖ • unit j = j := smul_inv_smul₀ h.ne' _

lemma unit_distance (h : 0 < ‖j‖) (k : 0 < ‖j'‖) :
    ‖j‖ * dist (unit j) (unit j') ≤ 2*dist j j' := by
  rw [dist_eq_norm,show ‖j‖ * ‖unit j - unit j'‖ = ‖‖j‖ • (unit j-unit j')‖ by
    rw [norm_smul,Real.norm_of_nonneg h.le],smul_sub,rescale h]
  have eq : j-‖j‖ • unit j' = j-j' + (j' - ‖j‖ • unit j') := by abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have norm : ‖j' - ‖j‖ • unit j'‖ ≤ ‖j-j'‖ := by
    have e : j' - ‖j‖ • unit j' = (‖j'‖-‖j‖) • unit j' := by rw [sub_smul,rescale k]
    rw [e,norm_smul,unit_norm k,Real.norm_eq_abs,mul_one,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [dist_eq_norm,two_mul]
  exact add_le_add le_rfl norm

theorem directions (hp : 0 < p) (a : p^(0.001:ℝ) ≤ ‖j‖) (b : p^(0.001:ℝ) ≤ ‖j'‖)
    (q : dist j j' ≤ L*p^(0.39:ℝ)) :
    dist (unit j) (unit j') ≤ 2*L*p^(0.39-0.001:ℝ) := by
  have r := Real.rpow_pos_of_pos hp (0.001:ℝ)
  have d := (mul_le_mul_of_nonneg_right a (dist_nonneg (x:=unit j) (y:=unit j'))).trans
    (unit_distance (r.trans_le a) (r.trans_le b))
  have h := d.trans (mul_le_mul_of_nonneg_left q (by norm_num))
  rw [Real.rpow_sub hp,←mul_div_assoc,le_div_iff₀ r,mul_comm (dist _ _),mul_assoc]
  exact h

end
end CoulombR12.SharedDetails
