import CoulombR12.Straight.Ends

/-! The exact full-line vector impulse and the cancellation of the longitudinal component. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Straight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval ContDiff
variable {n : ℕ} {t u b r d w N : ℝ} {p v : R3}

lemma absolute (h : ⟪p,v⟫ = 0) (bp : 0 < ‖p‖) (wp : 0 < ‖v‖) :
    Integrable (fun t : ℝ => coulombK (p+t • v)) := by
  refine (inverse bp wp).mono' (measurable_coulombK.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_coulombK,norm_eq h]

lemma opposite (h : ⟪p,v⟫ = 0) (t : ℝ) :
    coulombK (p+t • v) + coulombK (p+(-t) • v) =
      (2*coeff ‖p‖ ‖v‖ t) • p := by
  simp only [coulombK,norm_eq h,even,coeff]
  module

/-- Integrating opposite times cancels the longitudinal component. -/
theorem impulse (h : ⟪p,v⟫ = 0) (bp : 0 < ‖p‖) (wp : 0 < ‖v‖) :
    (∫ t : ℝ, coulombK (p+t • v)) = (2/(‖v‖*‖p‖^2)) • p := by
  have i := absolute h bp wp
  have a : (∫ t : ℝ, coulombK (p+t • v)) + (∫ t : ℝ, coulombK (p+t • v)) =
      (2*(2/(‖v‖*‖p‖^2))) • p := by
    conv_lhs => rhs; rw [← integral_neg_eq_self (fun t : ℝ => coulombK (p+t • v)) volume]
    rw [←integral_add i i.comp_neg]
    simp_rw [opposite h,integral_smul_const,integral_const_mul,coefficient bp wp]
  apply smul_right_injective R3 (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [two_smul ℝ,a,mul_smul]

end
end CoulombR12.Straight
