import CoulombR12.ClampedField.Derivative

/-! All three bounds for the smooth comparison ODE for each relative position, velocity and available time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

theorem force_half (ht : t ∈ Icc 0 H) (u : R3) :
    (∫ s in (0:ℝ)..t, ‖P.accel a₀ y h s u‖) ≤ P.impulse ∧
    (∫ s in (0:ℝ)..t, s * ‖P.accel a₀ y h s u‖) ≤ P.moment t ∧
    (∫ s in (0:ℝ)..t, ‖fderiv ℝ (P.accel a₀ y h s) u‖) ≤ 2*P.small := by
  have c := (P.accel_cont a₀ y h u).norm
  have b (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖P.accel a₀ y h s u‖ ≤ P.major*(1/(P.p+P.q*s)^2) := by
    rw [P.evaluated a₀ y h ⟨hs.1,hs.2.trans ht.2⟩]
    exact P.sized hs.1 _
  refine ⟨P.total ht.1 (c.intervalIntegrable _ _) b,?_,?_⟩
  · exact P.first ht.1 ((continuous_id.mul c).intervalIntegrable _ _)
      (fun s hs => mul_le_mul_of_nonneg_left (b s hs) hs.1)
  rw [mul_comm]
  exact P.variation ht.1 ((P.derivative_cont a₀ y h u).norm.intervalIntegrable _ _)
    (by norm_num) (fun s hs => P.derivative_bound a₀ y h ⟨hs.1,hs.2.trans ht.2⟩ u)

lemma impulse_norm (ht : t ∈ Icc 0 H) (u : R3) :
    ‖P.impulseAt a₀ y h t u‖ ≤ P.impulse :=
  (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (P.force_half a₀ y h ht u).1

lemma deflection (ht : t ∈ Icc 0 H) (u : R3) :
    ‖P.dVel a₀ y h t u - u‖ ≤ 2*P.impulse := by
  rw [P.evaluated_vel a₀ y h ht,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num)]
  exact mul_le_mul_of_nonneg_left (P.impulse_norm a₀ y h ht u) (by norm_num)

end Scale

end
end CoulombR12.ClampedField
