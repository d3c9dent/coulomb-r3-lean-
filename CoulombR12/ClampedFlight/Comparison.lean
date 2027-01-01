import CoulombR12.ClampedFlight.Cost
import CoulombR12.ClampedField.Logarithm

/-! Either member of the comparison pair pays at most the full first moment. This includes dates before time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

open ClampedField
variable {σ H : ℝ} {P : ClampedField.Scale} {y u : R3} {a₀ : 0 ≤ H} {h : P.small ≤ 1/4}

theorem integrable (P : ClampedField.Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)
    (σ : ℝ) (u : R3) (a b : ℝ) : IntegrableOn (fun r => P.B a₀ y h σ r u) (Icc a b) := by
  have eq : (fun r => P.B a₀ y h σ r u) =
      (Ioi 0).indicator (fun r => P.aroundPin a₀ y h σ r u) := by
    funext r
    by_cases g : 0 < r <;> simp [ClampedField.Scale.B, g]
  rw [eq]
  exact ((P.around_cont a₀ y h σ u).continuousOn.integrableOn_compact
    isCompact_Icc).indicator measurableSet_Ioi

theorem charge (hs : σ ∈ Icc 0 H) (ht : t ≤ H)
    (side : ∀ r, ‖force r‖ = ‖P.B a₀ y h σ r u‖) :
    (∫ r in uIcc σ t, |r-σ| * ‖force r‖) ≤ P.moment σ + P.moment (H-σ) := by
  have l : min t 0 ≤ 0 := min_le_right ..
  have s : uIcc σ t ⊆ Icc (min t 0) H :=
    uIcc_subset_Icc ⟨l.trans hs.1,hs.2⟩ ⟨min_le_left ..,ht⟩
  have b := (P.cycle_force a₀ y h l hs u).2.1
  rw [intervalIntegral.integral_of_le (l.trans a₀),←integral_Icc_eq_integral_Ioc] at b
  simp only [side]
  apply le_trans _ b
  have hi : IntegrableOn (fun r => |r-σ| * ‖P.B a₀ y h σ r u‖) (Icc (min t 0) H) :=
    IntegrableOn.continuousOn_mul (by fun_prop)
      (integrable P a₀ y h σ u _ _).norm isCompact_Icc
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (Eventually.of_forall s)

end
end CoulombR12.ClampedFlight
