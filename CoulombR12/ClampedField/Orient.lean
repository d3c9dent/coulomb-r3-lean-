import CoulombR12.ClampedField.Join

/-! Signed change of time in the two velocity impulses, allowing either interval to be degenerate. -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma forward_interval (f : ℝ → E) (σ t : ℝ) :
    (∫ s in σ..t, f s) = ∫ s in (0:ℝ)..(t-σ), f (σ+s) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]

lemma backward_interval (f : ℝ → E) (σ t : ℝ) :
    (∫ s in t..σ, f s) = ∫ s in (0:ℝ)..(σ-t), f (σ-s) := by
  rw [intervalIntegral.integral_comp_sub_left,sub_sub_cancel,sub_zero]

lemma rate_after (ht : σ ≤ t) (u : R3) :
    P.rate a₀ y h σ t u = P.impulseAt a₀ y h (t-σ) u := by
  rw [rate,forward_interval,impulseAt]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr ht)]
  intro s hs
  dsimp only
  rw [P.after a₀ y h (le_add_of_nonneg_right (a:=σ) hs.1),add_sub_cancel_left]

lemma rate_before (ht : t ≤ σ) (u : R3) :
    P.rate a₀ y h σ t u = -P.impulseAt a₀ y h (σ-t) (-u) := by
  rw [rate,intervalIntegral.integral_symm,backward_interval,impulseAt]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr ht)]
  intro s hs
  dsimp only
  rw [P.before a₀ y h (sub_le_self σ hs.1),sub_sub_cancel]

end Scale

end
end CoulombR12.ClampedField
