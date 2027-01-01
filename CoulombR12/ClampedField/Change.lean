import CoulombR12.ClampedField.Jacobian

/-! A signed partial impulse for all target dates, including the whole negative-time segment. -/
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

theorem change_smooth (hs : σ ∈ Icc 0 H) (ht : t ≤ H) :
    ContDiff ℝ ∞ (P.change a₀ y h σ t) := by
  have u : max t 0 ≤ H := max_le ht a₀
  have d : 0 ≤ max t 0 := le_max_right ..
  have e : P.change a₀ y h σ t = P.rate a₀ y h σ (max t 0) :=
    funext (P.change_eq a₀ y h hs.1 t)
  rw [e]
  rcases le_total σ (max t 0) with g|g
  · rw [show P.rate a₀ y h σ (max t 0) = P.impulseAt a₀ y h (max t 0-σ) by
      exact funext (P.rate_after a₀ y h g)]
    exact P.impulse_smooth a₀ y h ⟨sub_nonneg.mpr g,by linarith [hs.1]⟩
  rw [show P.rate a₀ y h σ (max t 0) = fun v => -P.impulseAt a₀ y h (σ-max t 0) (-v) by
    exact funext (P.rate_before a₀ y h g)]
  have v : σ-max t 0 ∈ Icc 0 H := ⟨sub_nonneg.mpr g,by linarith [hs.2]⟩
  exact ((P.impulse_smooth a₀ y h v).comp (contDiff_id.neg)).neg

theorem change_variation (hs : σ ∈ Icc 0 H) (ht : t ≤ H) (u v : R3) :
    ‖P.change a₀ y h σ t u-P.change a₀ y h σ t v‖ ≤ 2*P.small * ‖u-v‖ := by
  have j : max t 0 ≤ H := max_le ht a₀
  have d : 0 ≤ max t 0 := le_max_right ..
  rw [P.change_eq a₀ y h hs.1,P.change_eq a₀ y h hs.1]
  rcases le_total σ (max t 0) with g|g
  · rw [P.rate_after a₀ y h g,P.rate_after a₀ y h g]
    exact P.impulse_variation a₀ y h ⟨sub_nonneg.mpr g,by linarith [hs.1]⟩ _ _
  rw [P.rate_before a₀ y h g,P.rate_before a₀ y h g,neg_sub_neg,norm_sub_rev]
  have k := P.impulse_variation a₀ y h (t:=σ-max t 0)
    ⟨sub_nonneg.mpr g,by linarith [hs.2]⟩ (-u) (-v)
  rwa [neg_sub_neg,norm_sub_rev v u] at k

end Scale

end
end CoulombR12.ClampedField
