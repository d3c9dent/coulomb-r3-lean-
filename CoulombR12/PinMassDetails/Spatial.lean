import CoulombR12.DensityDetails.Block

/-! Second free-pin integral on an arbitrary time restriction, with the original normalization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PinMassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.FreePin
variable {N c l R a : ℝ}
set_option synthInstance.maxSize 8192

def spatial (N c R l : ℝ) (J : Set ℝ) :=
  ENNReal.ofReal (l⁻¹) *
    ∫⁻ _t in J, ∫⁻ p in phase N c R, ENNReal.ofReal ((‖p.1‖^2)⁻¹) ∂(volume.prod volume)

lemma annular (s R : ℝ) : S s R 2 ≤ V R := by
  unfold S V
  apply lintegral_mono_set
  intro x hx
  simpa [FreePin.ball] using hx.2

lemma spatial_exact (J : Set ℝ) :
    spatial N c R l J =
      (ENNReal.ofReal (l⁻¹) * volume J) * (S (c/N) R 2 * volume (FreePin.ball R)) := by
  rw [spatial, phase_eq,←Measure.prod_restrict,lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  unfold S
  ac_rfl

theorem second (hl : 0 < l) (J : Set ℝ) (hj : volume J ≤ ENNReal.ofReal l) :
    spatial N c R l J ≤ V R * volume (FreePin.ball R) := by
  rw [spatial_exact]
  have h1 : ENNReal.ofReal (l⁻¹) * volume J ≤ 1 := calc
    _ ≤ ENNReal.ofReal (l⁻¹) * ENNReal.ofReal l := by gcongr
    _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hl.ne',ENNReal.ofReal_one]
  exact (mul_le_mul' h1 (mul_le_mul_left (annular _ R) _)).trans_eq (one_mul _)

end
end CoulombR12.PinMassDetails
