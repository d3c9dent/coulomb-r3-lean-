import CoulombR12.ClampedField.Split

/-! Splitting mass, first moment and the integrated derivative on arbitrary intervals containing the pin. -/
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

variable {t₀ t₁ : ℝ}

lemma split_norm (l : t₀ ≤ σ) (r : σ ≤ t₁) (u : R3) :
    (∫ t in t₀..t₁, ‖P.aroundPin a₀ y h σ t u‖) =
      (∫ s in (0:ℝ)..(σ-t₀), ‖P.accel a₀ y h s (-u)‖) +
        ∫ s in (0:ℝ)..(t₁-σ), ‖P.accel a₀ y h s u‖ :=
  split_time l r _ (P.accel_cont a₀ y h (-u)).norm (P.accel_cont a₀ y h u).norm
    (fun _ w => congrArg norm (P.before a₀ y h w _))
    (fun _ w => congrArg norm (P.after a₀ y h w _))

lemma split_moment (l : t₀ ≤ σ) (r : σ ≤ t₁) (u : R3) :
    (∫ t in t₀..t₁, |t-σ| * ‖P.aroundPin a₀ y h σ t u‖) =
      (∫ s in (0:ℝ)..(σ-t₀), s * ‖P.accel a₀ y h s (-u)‖) +
        ∫ s in (0:ℝ)..(t₁-σ), s * ‖P.accel a₀ y h s u‖ := by
  refine split_time l r _ (continuous_id.mul (P.accel_cont a₀ y h (-u)).norm)
    (continuous_id.mul (P.accel_cont a₀ y h u).norm) ?_ ?_
  · intro t w
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w),P.before a₀ y h w]
  intro t w
  rw [abs_of_nonneg (sub_nonneg.mpr w),P.after a₀ y h w]

lemma split_derivative (l : t₀ ≤ σ) (r : σ ≤ t₁) (u : R3) :
    (∫ t in t₀..t₁, ‖fderiv ℝ (P.aroundPin a₀ y h σ t) u‖) =
      (∫ s in (0:ℝ)..(σ-t₀), ‖fderiv ℝ (P.accel a₀ y h s) (-u)‖) +
        ∫ s in (0:ℝ)..(t₁-σ), ‖fderiv ℝ (P.accel a₀ y h s) u‖ := by
  refine split_time l r _ (P.derivative_cont a₀ y h (-u)).norm
    (P.derivative_cont a₀ y h u).norm ?_ ?_
  · intro t w
    rw [show P.aroundPin a₀ y h σ t = fun v => P.accel a₀ y h (σ-t) (-v) by
      funext v;exact P.before a₀ y h w _,norm_reverse (P.accel_smooth a₀ y h _)]
  intro t w
  rw [show P.aroundPin a₀ y h σ t = P.accel a₀ y h (t-σ) by
    funext v;exact P.after a₀ y h w _]

end Scale

end
end CoulombR12.ClampedField
