import CoulombR12.BiasDetails.Odd

/-! An integrable velocity majorant for d squared divided by R squared. The exceptional velocity v is a null singleton. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BiasDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b d : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def dominator (c : ℝ) (v : R3) (w : R3) : ℝ :=
  (closedBall (0:R3) c).indicator (fun _ => (1:ℝ)) w +
  (inside v 1).indicator (fun w => (‖v-w‖^2)⁻¹) w

theorem positive (c : ℝ) (v w : R3) : 0 ≤ dominator c v w :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => by positivity) _)

theorem velocity (c : ℝ) (cp : 0 ≤ c) (v : R3) :
    Integrable (dominator c v) volume ∧
    (∫ w, dominator c v w) ≤ (c^3+64)*unitBallVolumeR3 := by
  obtain ⟨a,b⟩ := setIntegral_inv_norm_sq_ball_zero_le v zero_lt_one
  have e : Integrable ((closedBall (0:R3) c).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (hs:=measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have u : Integrable ((inside v 1).indicator (fun w => (‖v-w‖^2)⁻¹)) volume := a.integrable_indicator (measurable_inside v 1)
  refine ⟨e.add u,?_⟩
  unfold dominator
  rw [integral_add e u,integral_indicator measurableSet_closedBall,
    integral_indicator (measurable_inside v 1),setIntegral_const,smul_eq_mul,
    volume_real_closedBall_R3 _ cp,mul_one,add_mul]
  exact add_le_add (le_refl _) (by simpa [inside] using b)

theorem dominates {v w : R3} {c : ℝ} (rp : 0 < R) (ne : w ≠ v)
    (h : w ∈ closedBall (0:R3) c) :
    (R / min 1 (max (Real.sqrt R) ‖v-w‖))^2 ≤ R^2 * dominator c v w := by
  have p : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  rw [dominator,indicator_of_mem h,div_pow,div_eq_mul_inv]
  gcongr
  by_cases l : ‖v-w‖ < 1
  · rw [indicator_of_mem (show w ∈ inside v 1 from l)]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    gcongr
    exact le_min l.le (le_max_right ..)
  rw [indicator_of_notMem (show w ∉ inside v 1 from l),
    min_eq_left ((le_of_not_gt l).trans (le_max_right ..))]
  simp

end
end CoulombR12.BiasDetails
