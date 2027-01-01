import CoulombR12.ClampedFlight.Forward

/-! Reverse stability follows by reflecting the full interval while keeping the L¹ cost unchanged. -/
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

theorem backward
    (hab : a ≤ b) (hL : 0 ≤ L) (hd : 0 ≤ D) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (mass : (∫ t in a..b, ‖g t‖) ≤ D)
    (hstart : ‖Z.x b - Y.x b‖ + ‖Z.v b + g b - Y.v b‖ ≤ A) :
    ∀ t ∈ Icc a b, ‖Z.x t - Y.x t‖ + ‖Z.v t + g t - Y.v t‖ ≤
      (A + D) * Real.exp ((b - a) * (1 + L)) := by
  let ρ (t : ℝ) := a + b - t
  have hr : MapsTo ρ (Icc a b) (Icc a b) := fun t ht =>
    ⟨by dsimp [ρ]; linarith [ht.2], by dsimp [ρ]; linarith [ht.1]⟩
  have hc : Continuous ρ := continuous_const.sub continuous_id
  have hh := forward hab hL hd hA Z.reverse Y.reverse
    (fun t ht => hLip _ (hr ht)) (fun t => -g (ρ t))
    (hg.comp hc.continuousOn hr).neg ?_ ?_ ?_
  · intro t ht
    have u := hh (ρ t) (hr ht)
    change ‖Z.x (ρ (ρ t)) - Y.x (ρ (ρ t))‖ +
      ‖-Z.v (ρ (ρ t)) + -g (ρ (ρ t)) - -Y.v (ρ (ρ t))‖ ≤ _ at u
    rw [show ρ (ρ t) = t by dsimp [ρ]; ring,show -Z.v t + -g t - -Y.v t =
      -(Z.v t + g t - Y.v t) by abel,norm_neg] at u
    exact u
  · intro u hu v hv
    change (-Z.v (ρ v) + -g (ρ v)) - (-Z.v (ρ u) + -g (ρ u)) =
      ∫ t in u..v, (fun s => field s (Z.x s)) (a + b - t)
    rw [intervalIntegral.integral_comp_sub_left (fun s => field s (Z.x s)), ← hcorrect _ (hr hv) _ (hr hu)]
    abel
  · simp only [norm_neg,ρ]
    rw [intervalIntegral.integral_comp_sub_left (fun t => ‖g t‖),
      add_sub_cancel_right,add_sub_cancel_left]
    exact mass
  · change ‖Z.x (ρ a) - Y.x (ρ a)‖ + ‖-Z.v (ρ a) + -g (ρ a) - -Y.v (ρ a)‖ ≤ _
    rw [show ρ a = b by dsimp [ρ]; ring, show -Z.v b + -g b - -Y.v b =
      -(Z.v b + g b - Y.v b) by abel, norm_neg]
    exact hstart

end
end CoulombR12.ClampedFlight
