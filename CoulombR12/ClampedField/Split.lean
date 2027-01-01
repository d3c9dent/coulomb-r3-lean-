import CoulombR12.ClampedField.Equation

/-! Splitting the time integral at an arbitrary pin and reversing the relative velocity without changing the operator norm. -/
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

lemma split_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (a : t₀ ≤ σ) (b : σ ≤ t₁) (f : ℝ → E) {l r : ℝ → E}
    (lc : Continuous l) (rc : Continuous r)
    (left : ∀ t ≤ σ, f t = l (σ-t)) (right : ∀ t ≥ σ, f t = r (t-σ)) :
    (∫ t in t₀..t₁, f t) = (∫ s in (0:ℝ)..(σ-t₀), l s) +
      ∫ s in (0:ℝ)..(t₁-σ), r s := by
  have i : IntervalIntegrable f volume t₀ σ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le a]
    exact (lc.comp (continuous_const.sub continuous_id)).continuousOn.congr
      fun t ht => left t ht.2
  have j : IntervalIntegrable f volume σ t₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le b]
    exact (rc.comp (continuous_id.sub continuous_const)).continuousOn.congr
      fun t ht => right t ht.1
  rw [←intervalIntegral.integral_add_adjacent_intervals i j,
    Scale.backward_interval f σ t₀,Scale.forward_interval f σ t₁]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sub_nonneg.mpr a)]
    intro s hs
    dsimp only
    rw [left _ (sub_le_self _ hs.1),sub_sub_cancel]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr b)]
  intro s hs
  dsimp only
  rw [right _ (le_add_of_nonneg_right hs.1),add_sub_cancel_left]

lemma norm_reverse {f : R3 → R3} (hf : ContDiff ℝ ∞ f) (u : R3) :
    ‖fderiv ℝ (fun v => f (-v)) u‖ = ‖fderiv ℝ f (-u)‖ := by
  have d : HasFDerivAt (fun v => f (-v)) (-(fderiv ℝ f (-u))) u := by
    have a := (((hf.differentiable (by simp)) (-u)).hasFDerivAt).comp u
      (hasFDerivAt_id (𝕜:=ℝ) u).neg
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using a
  rw [d.fderiv,norm_neg]

end
end CoulombR12.ClampedField
