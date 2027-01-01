import CoulombR12.ClampedField.Parameters
import CoulombR12.ClampedField.Radial

/-! The three half-interval integrals in cycle:force with explicit constants. -/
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

namespace Scale
variable (P : Scale) {g : ℝ → ℝ}

theorem total (ht : 0 ≤ t) (i : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Icc 0 t, g s ≤ P.major * (1/(P.p+P.q*s)^2)) :
    (∫ s in (0:ℝ)..t, g s) ≤ P.impulse := by
  apply (intervalIntegral.integral_mono_on ht i
    ((inv_integrable P.hp P.hq ht 2).const_mul P.major) h).trans
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (integrated_sq P.hp P.hq ht) P.maj_pos.le).trans_eq
  unfold impulse
  ring

theorem first (ht : 0 ≤ t) (i : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Icc 0 t, g s ≤ s*(P.major * (1/(P.p+P.q*s)^2))) :
    (∫ s in (0:ℝ)..t, g s) ≤ P.moment t := by
  refine (intervalIntegral.integral_mono_on ht i
    ((inv_integrable P.hp P.hq ht 1).const_mul (P.major/P.q)) ?_).trans_eq ?_
  · intro s hs
    refine (h s hs).trans ?_
    have q := P.hq
    have m := P.maj_pos
    have d : 0 < P.p + P.q*s := add_pos_of_pos_of_nonneg P.hp (mul_nonneg q.le hs.1)
    have d' : 0 < P.p+s*P.q := by rwa [mul_comm s]
    field_simp
    linarith [P.hp]
  rw [intervalIntegral.integral_const_mul,integrated_log P.hp P.hq ht]
  unfold moment
  ring

theorem variation (ht : 0 ≤ t) (i : IntervalIntegrable g volume 0 t)
    (m : 0 ≤ K) (h : ∀ s ∈ Icc 0 t, g s ≤ P.slope/(P.p+P.q*s)^3 * (s*K)) :
    (∫ s in (0:ℝ)..t, g s) ≤ P.small*K := by
  refine (intervalIntegral.integral_mono_on ht i
    ((inv_integrable P.hp P.hq ht 2).const_mul (P.slope/P.q*K)) ?_).trans ?_
  · intro s hs
    refine (h s hs).trans ?_
    have q := P.hq
    have k := P.slope_pos
    have d : 0 < P.p + P.q*s := add_pos_of_pos_of_nonneg P.hp (mul_nonneg q.le hs.1)
    rw [mul_comm s K,←mul_assoc,mul_right_comm (P.slope/_) K s,mul_right_comm (P.slope/P.q) K]
    refine mul_le_mul_of_nonneg_right ?_ m
    field_simp
    linarith [P.hp]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (integrated_sq P.hp P.hq ht)
    (mul_nonneg (div_nonneg P.slope_pos.le P.hq.le) m)).trans_eq
  unfold small
  ring

end Scale

end
end CoulombR12.ClampedField
