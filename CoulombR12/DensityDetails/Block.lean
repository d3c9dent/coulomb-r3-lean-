import CoulombR12.DensityDetails.Speed

/-! Tonelli bound for the W term on a block through the intermediate logarithmic velocity integral, before normalization by A₀L. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open FreePin
variable {N l : ℝ}

theorem main_phase (np : 0 < N) (cp : 0 < c) :
    (∫⁻ p in phase N c R, ENNReal.ofReal (W N ‖p.1‖ ‖p.2‖) ∂(volume.prod volume)) ≤
      S (c/N) R 3 * integralV R := by
  rw [phase_eq,←Measure.prod_restrict, lintegral_prod _ (by unfold W q; fun_prop)]
  unfold S integralV
  rw [← lintegral_mul_const _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (ann (c/N) R) by unfold ann; measurability)]
    with x hx
  rw [←lintegral_const_mul _ (by unfold factor; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ v : R3 ∂volume, v ≠ 0 by simp [ae_iff])] with v hv
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (domination ((div_pos cp np).trans_le hx.1) (norm_pos_iff.mpr hv))

theorem main_block (hn : 3 ≤ N) (cp : 0 < c) (hr : 1 ≤ R) (hs : c/N ≤ R)
    (J : Set ℝ) (hj : volume J ≤ ENNReal.ofReal l) :
    (∫⁻ _t in J, ∫⁻ p in phase N c R, ENNReal.ofReal (W N ‖p.1‖ ‖p.2‖) ∂(volume.prod volume))
    ≤ ENNReal.ofReal l * (ENNReal.ofReal (K c R * Real.log N) * integralV R) := by
  rw [lintegral_const, Measure.restrict_apply_univ,mul_comm]
  exact mul_le_mul' hj ((main_phase (by linarith) cp).trans
    (mul_le_mul_left (cube hn cp hr hs) _))

end
end CoulombR12.DensityDetails
