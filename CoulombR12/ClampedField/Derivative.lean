import CoulombR12.ClampedField.Evaluate

/-! Velocity derivative of the prescribed acceleration, continuous in time also at the two endpoints of a half interval. -/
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

def series := (P.input a₀ y) ∘ P.velocity a₀ y h

lemma series_smooth : ContDiff ℝ ∞ (P.series a₀ y h) :=
  (P.input_smooth a₀ y).comp (P.velocity_smooth a₀ y h)

theorem accel_smooth (t : ℝ) : ContDiff ℝ ∞ (P.accel a₀ y h t) :=
  (ContinuousMap.evalCLM ℝ (projIcc 0 H a₀ t) (M:=R3)).contDiff.comp (P.series_smooth a₀ y h)

lemma accel_derivative (u : R3) (t : ℝ) :
    fderiv ℝ (P.accel a₀ y h t) u =
      (ContinuousMap.evalCLM ℝ (projIcc 0 H a₀ t) (M:=R3)).comp
        (fderiv ℝ (P.series a₀ y h) u) :=
  ((ContinuousMap.evalCLM ℝ (projIcc 0 H a₀ t) (M:=R3)).hasFDerivAt.comp u
    (((P.series_smooth a₀ y h).differentiable (by simp)) u).hasFDerivAt).fderiv

lemma derivative_cont (u : R3) : Continuous (fun t => fderiv ℝ (P.accel a₀ y h t) u) := by
  rw [continuous_clm_apply]
  intro v
  simp only [accel_derivative]
  exact cont_curve a₀ ((fderiv ℝ (P.series a₀ y h) u) v)

lemma derivative_bound (ht : t ∈ Icc 0 H) (u : R3) :
    ‖fderiv ℝ (P.accel a₀ y h t) u‖ ≤ P.slope/(P.p+P.q*t)^3 * (t*2) := by
  have d := ht.1
  have r := P.slope_pos
  have pp := P.hp
  have qp := P.hq
  let L : ℝ≥0 := ⟨P.slope/(P.p+P.q*t)^3 * (t*2),by positivity⟩
  have l : LipschitzWith L (P.accel a₀ y h t) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [dist_eq_norm,dist_eq_norm]
      exact P.force_variation a₀ y h ht z w
  exact norm_fderiv_le_of_lipschitz ℝ l

theorem impulse_smooth (ht : t ∈ Icc 0 H) : ContDiff ℝ ∞ (P.impulseAt a₀ y h t) := by
  let ev := ContinuousMap.evalCLM ℝ (⟨t,ht⟩ : Seg H) (M:=R3)
  exact ev.contDiff.comp ((P.half_smooth a₀ y).comp (P.velocity_smooth a₀ y h))

end Scale

end
end CoulombR12.ClampedField
