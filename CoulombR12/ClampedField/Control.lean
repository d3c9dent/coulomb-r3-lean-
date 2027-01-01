import CoulombR12.ClampedField.Path

/-! A uniform bound on the entire velocity integral, including its partial values. -/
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

lemma diff (s : Seg H) :
    ‖P.input a₀ y V s - P.input a₀ y W s‖ ≤
      P.slope/(P.p+P.q*s.val)^3 * (s.val * ‖V-W‖) := by
  rw [input_at,input_at]
  apply (P.varied s.property.1 _ _).trans
  have sp := P.slope_pos
  have pp := P.hp
  have qp := P.hq
  have u := s.property.1
  exact mul_le_mul_of_nonneg_left (move a₀ y V W s) (by positivity)

def half : Path H R3 := volumePrim a₀ (P.input a₀ y V)

lemma integral_diff (t : Seg H) :
    (∫ s in (0:ℝ)..t.val, ‖curve a₀ (P.input a₀ y V - P.input a₀ y W) s‖) ≤
      P.small * ‖V-W‖ := by
  refine P.variation t.property.1 ((cont_curve a₀ _).norm.intervalIntegrable _ _)
    (norm_nonneg _) ?_
  intro s hs
  have h : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans t.property.2⟩
  rw [at_curve a₀ _ h]
  exact P.diff a₀ y V W ⟨s,h⟩

lemma half_step (t : Seg H) :
    ‖P.half a₀ y V t - P.half a₀ y W t‖ ≤ P.small * ‖V-W‖ := by
  change ‖(volumePrim a₀ (P.input a₀ y V)-volumePrim a₀ (P.input a₀ y W)) t‖ ≤ _
  rw [←map_sub,vol_apply]
  exact (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
    (P.integral_diff a₀ y V W t)

lemma half_bound :
    ‖P.half a₀ y V - P.half a₀ y W‖ ≤ P.small * ‖V-W‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg P.small_pos.le (norm_nonneg _))).2
    (P.half_step a₀ y V W)

theorem half_smooth : ContDiff ℝ ∞ (P.half a₀ y) :=
  (ContinuousLinearMap.contDiff (E:=Path H R3) (F:=Path H R3) (volumePrim a₀)).comp (P.input_smooth a₀ y)

end Scale

end
end CoulombR12.ClampedField
