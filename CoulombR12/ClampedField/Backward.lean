import CoulombR12.ClampedField.Effective

/-! The transformation in integral:backward, and a joint substitution estimate for arbitrary nonnegative observables. -/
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

theorem ValidChange.integrate {f : Pair → Pair} (q : ValidChange f)
    (g : Pair → ℝ≥0∞) :
    (∫⁻ w, g (f w)) ≤ 2 * ∫⁻ w, g w := by
  let : (volume : Measure Pair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod];exact Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ x ∈ (univ : Set Pair), HasFDerivWithinAt (invFun f)
      (fderiv ℝ (invFun f) x) univ x :=
    fun x _ => ((q.smooth_inverse.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have b := rightInverse_invFun q.bij.2
  have ii : InjOn (invFun f) univ := b.injective.injOn
  have v := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hd ii
    (fun w => g (f w))
  rw [Set.image_univ,(invFun_surjective q.bij.1).range_eq,Measure.restrict_univ] at v
  rw [v,←lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro w
  dsimp only
  rw [b w]
  exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal (q.upper w)) _

namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

theorem integral_backward (hs : σ ∈ Icc 0 H) (j : 4*P.small ≤ tolerance) :
    ValidChange (fun w : Pair =>
      (w.1 - ∫ r in (0:ℝ)..σ, P.B a₀ y h σ r (w.1 - w.2),
       w.2 + ∫ r in (0:ℝ)..σ, P.B a₀ y h σ r (w.1 - w.2))) := by
  rw [show (fun w : Pair =>
      (w.1 - ∫ r in (0:ℝ)..σ, P.B a₀ y h σ r (w.1 - w.2),
       w.2 + ∫ r in (0:ℝ)..σ, P.B a₀ y h σ r (w.1 - w.2))) =
      P.effective a₀ y h σ 0 0 by
    funext w
    rw [effective,intervalIntegral.integral_symm (a:=σ) (b:=0),sub_neg_eq_add]
    simp only [sub_eq_add_neg] ]
  exact P.cycle_eff a₀ y h hs a₀ a₀ j

end Scale

end
end CoulombR12.ClampedField
