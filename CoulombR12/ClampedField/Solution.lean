import CoulombR12.ClampedField.Control

/-! Solve the velocity equation for all pin velocities. The inverse function theorem on continuous paths gives smooth dependence. -/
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
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (V W : Path H R3)

def kick : Path H R3 := (2:ℝ) • P.half a₀ y V

theorem kick_close (h : P.small ≤ 1/4) : Close (P.kick a₀ y) := by
  intro S T
  rw [kick,kick,←smul_sub (2:ℝ) (P.half a₀ y S) (P.half a₀ y T),norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (P.half_bound a₀ y S T) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem kick_smooth : ContDiff ℝ ∞ (P.kick a₀ y) :=
  (contDiff_const (c:=(2:ℝ))).smul (P.half_smooth a₀ y)

variable (h : P.small ≤ 1/4)

def velocity (u : R3) : Path H R3 :=
  ((bijective (P.kick_close a₀ y h)).2 (CoulombR3.Section3.Orbit.const (Seg H) u)).choose

theorem relation (u : R3) :
    P.velocity a₀ y h u - P.kick a₀ y (P.velocity a₀ y h u) =
      CoulombR3.Section3.Orbit.const (Seg H) u :=
  ((bijective (P.kick_close a₀ y h)).2 _).choose_spec

theorem velocity_smooth : ContDiff ℝ ∞ (P.velocity a₀ y h) :=
  smooth_solution (P.kick_close a₀ y h) (P.kick_smooth a₀ y)
    (CoulombR3.Section3.Orbit.const (Seg H)) (ContinuousLinearMap.contDiff _)
    (P.relation a₀ y h)

theorem stability (u v : R3) : ‖P.velocity a₀ y h u - P.velocity a₀ y h v‖ ≤ 2 * ‖u-v‖ := by
  let f := P.velocity a₀ y h
  have e : f u - f v = CoulombR3.Section3.Orbit.const (Seg H) (u-v) +
      (P.kick a₀ y (f u)-P.kick a₀ y (f v)) := by
    rw [map_sub,←P.relation a₀ y h u,←P.relation a₀ y h v]
    unfold f
    abel
  have b : ‖CoulombR3.Section3.Orbit.const (Seg H) (u-v)‖ ≤ ‖u-v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  have l := (congrArg norm e).le.trans (norm_add_le _ _)
  change ‖f u-f v‖ ≤ _
  linarith only [l,b,P.kick_close a₀ y h (f u) (f v)]

end Scale

end
end CoulombR12.ClampedField
