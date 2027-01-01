import CoulombR12.ScatteringLaw.Polar
import CoulombR12.ScatteringLaw.Square

/-! Domination of the scattered radial law, with no exclusion at zero incoming speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

/-- The majorant du / |u| is locally finite. After the energy change it is
dominated by Lebesgue measure divided by the lower outgoing speed. -/
theorem radial {f : ℝ → ℝ≥0∞} (a : 0 ≤ A) (p : 0 < c) (m : Measurable f)
    (lo : ∀ r, r < c → f r = 0) :
    (∫⁻ x : R3, ENNReal.ofReal ‖x‖⁻¹ * f (Real.sqrt (‖x‖^2+A))) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ x : R3, f ‖x‖ := by
  let g (r : ℝ) := ENNReal.ofReal r⁻¹ * f (Real.sqrt (r^2+A))
  have h : Measurable g := by unfold g;fun_prop
  change (∫⁻ x : R3, g ‖x‖) ≤ _
  rw [polar h,polar m,mul_left_comm (ENNReal.ofReal c⁻¹)]
  apply mul_le_mul_right
  refine le_trans ?_ ((radix a f).trans ?_)
  · refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have b := mem_Ioi.mp hr
    change ENNReal.ofReal (r^2) * (ENNReal.ofReal r⁻¹ * _) ≤ _
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show r^2*r⁻¹=r by field_simp]
  rw [← lintegral_const_mul _ (show Measurable (fun r : ℝ => ENNReal.ofReal (r^2)*f r)
    from by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  rcases lt_or_ge r c with u|u
  · simp [lo r u]
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (by
    rw [inv_mul_eq_div,le_div_iff₀ p,sq]
    exact mul_le_mul_of_nonneg_left u (p.le.trans u))

end
end CoulombR12.ScatteringLaw
