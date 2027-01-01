import CoulombR12.ClampedField.Positive

/-! R12 cycle:force on the full signed interval and integral:partial on the exact incoming portion. -/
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

theorem cycle_force (ha : a ≤ 0) (hs : σ ∈ Icc 0 H) (u : R3) :
    (∫ t in a..H, ‖P.B a₀ y h σ t u‖) ≤ 2*P.impulse ∧
    (∫ t in a..H, |t-σ| * ‖P.B a₀ y h σ t u‖) ≤ P.moment σ + P.moment (H-σ) ∧
    (∫ t in a..H, ‖fderiv ℝ (P.B a₀ y h σ t) u‖) ≤ 4*P.small := by
  obtain ⟨l₁,l₂,l₃⟩ := P.force_half a₀ y h hs (-u)
  obtain ⟨r₁,r₂,r₃⟩ := P.force_half a₀ y h (t:=H-σ) ⟨sub_nonneg.mpr hs.2,
    sub_le_self _ hs.1⟩ u
  constructor
  · rw [P.clip_integral a₀ y h (σ:=σ) ha a₀ (fun _ f => ‖f u‖) (by simp),
      P.split_norm a₀ y h hs.1 hs.2,sub_zero,two_mul]
    exact add_le_add l₁ r₁
  constructor
  · rw [P.clip_integral a₀ y h (σ:=σ) ha a₀ (fun t f => |t-σ| * ‖f u‖) (by simp),
      P.split_moment a₀ y h hs.1 hs.2,sub_zero]
    exact add_le_add l₂ r₂
  rw [P.clip_integral a₀ y h (σ:=σ) ha a₀ (fun _ f => ‖fderiv ℝ f u‖) (by simp),
    P.split_derivative a₀ y h hs.1 hs.2,sub_zero]
  exact (add_le_add l₃ r₃).trans_eq (by ring)

theorem partial_core (hs : σ ∈ Icc 0 H) (u : R3) :
    (∫ t in (0:ℝ)..σ, ‖fderiv ℝ (P.B a₀ y h σ t) u‖) ≤ 2*P.small ∧
    (∫ t in (0:ℝ)..σ, |t-σ| * ‖P.B a₀ y h σ t u‖) ≤ P.moment σ := by
  have l := P.force_half a₀ y h hs (-u)
  constructor
  · rw [P.clip_integral a₀ y h (σ:=σ) le_rfl hs.1 (fun _ f => ‖fderiv ℝ f u‖) (by simp),
      P.split_derivative a₀ y h hs.1 le_rfl,sub_zero,sub_self,intervalIntegral.integral_same,add_zero]
    exact l.2.2
  rw [P.clip_integral a₀ y h (σ:=σ) le_rfl hs.1 (fun t f => |t-σ| * ‖f u‖) (by simp),
    P.split_moment a₀ y h hs.1 le_rfl,sub_zero,sub_self,intervalIntegral.integral_same,add_zero]
  exact l.2.1

end Scale

end
end CoulombR12.ClampedField
