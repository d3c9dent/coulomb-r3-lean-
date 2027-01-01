import CoulombR12.ClampedFlight.Tail

/-! Forward stability on the full interval with an integrated error budget. Adapted from Jump.Leg. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

theorem forward
    (hab : a ≤ b) (hL : 0 ≤ L) (hd : 0 ≤ D) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (mass : (∫ t in a..b, ‖g t‖) ≤ D)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ ≤ A) :
    ∀ t ∈ Icc a b, ‖Z.x t - Y.x t‖ + ‖Z.v t + g t - Y.v t‖ ≤
      (A + D) * Real.exp ((b - a) * (1 + L)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine roughHard_leg_stability_integrable hab hL
    (by positivity : 0 ≤ A + D)
    Z.continuous_x Y.continuous_x (Z.continuous_v.add hg) Y.continuous_v hg.neg
    ((Z.field_integrable a ha b hb).sub (Y.field_integrable a ha b hb))
    (fun t ht => hLip t ht _ _) ?_ ?_ ?_
  · intro t ht
    have hsub := uIcc_subset_Icc ha ht
    have hi : IntervalIntegrable Z.v volume a t := (Z.continuous_v.mono hsub).intervalIntegrable
    have hj : IntervalIntegrable Y.v volume a t := (Y.continuous_v.mono hsub).intervalIntegrable
    change _ = ∫ u in a..t, (Z.v u + g u - Y.v u) + -g u
    rw [show (fun u => (Z.v u + g u - Y.v u) + -g u) = (fun u => Z.v u - Y.v u) by
      funext u; abel]
    rw [intervalIntegral.integral_sub hi hj, ← Z.x_equation a ha t ht, ← Y.x_equation a ha t ht]
    abel
  · intro t ht
    have hY : Y.v t - Y.v a = ∫ u in a..t, field u (Y.x u) := by
      simpa only [Pi.zero_apply, add_zero] using Y.v_equation a ha t ht
    change (Z.v t + g t - Y.v t) - (Z.v a + g a - Y.v a) = _
    rw [intervalIntegral.integral_sub (Z.field_integrable a ha t ht) (Y.field_integrable a ha t ht),
      ← hcorrect a ha t ht, ← hY]
    abel
  · intro t ht
    change ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ + (∫ u in a..t, ‖-g u‖) ≤ _
    simp only [norm_neg]
    apply add_le_add hstart
    refine le_trans ?_ mass
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hab,
      ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (hg.norm.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall (Icc_subset_Icc_right ht.2))

end
end CoulombR12.ClampedFlight
