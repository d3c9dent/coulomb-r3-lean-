import CoulombR12.PinMassDetails.Spatial

/-! Undo the negative-time shear and cancel the variable length exactly, then integrate over the full balls. -/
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

def extra (R : ℝ) := ∫⁻ u in FreePin.ball R, ENNReal.ofReal (1+(‖u‖^2)⁻¹)

lemma extra_eq (R : ℝ) : extra R = volume (FreePin.ball R) + V R := by
  unfold extra V
  simp_rw [ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (‖_‖^2 : ℝ)⁻¹)]
  rw [lintegral_add_left (by fun_prop)]
  simp

lemma extra_finite (R : ℝ) : extra R < ⊤ := by
  rw [extra_eq]
  exact ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, V_fin _⟩

theorem negative_exact (hN : 0 < N) (hc : 0 < c) (hR : 1 ≤ R) (ha : 0 < a) :
    FreePin.neg N c R a univ =
      ∫⁻ p in phase N c R, ENNReal.ofReal ((‖p.1‖^2 * q N ‖p.1‖ ‖p.2‖ ^ 2)⁻¹)
        ∂(volume.prod volume) := by
  have hm : Measurable shear := by unfold shear; fun_prop
  rw [FreePin.neg, Measure.map_apply hm MeasurableSet.univ, preimage_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,base,lintegral_prod_symm _ (by
      apply Measurable.aemeasurable
      simp only [indicator,mem_Icc]
      unfold initial b q
      exact Measurable.ite (by measurability) (by fun_prop) (by fun_prop))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (phase N c R) by unfold phase; measurability)] with p hp
  have hr := lt_of_lt_of_le (div_pos hc hN) hp.1
  have hq := (q_bounds (N:=N) hr (norm_nonneg p.2) hR hp.2.2).1
  have hb : 0 < b a N ‖p.1‖ ‖p.2‖ := lt_min ha (div_pos hr hq)
  simp only [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, zero_sub,neg_neg]
  rw [← ENNReal.ofReal_mul (by unfold initial; positivity)]
  congr 1
  unfold initial
  field_simp

theorem third (hn : 0 < N) (hc : 0 < c) (hr : 1 ≤ R) (ha : 0 < a) :
    FreePin.neg N c R a univ ≤ ENNReal.ofReal (R^2) * V R * extra R := by
  apply (neg_mass hn hc hr ha).trans
  rw [extra_eq]
  exact mul_le_mul' (mul_le_mul_right (annular _ R) _) le_add_self

end
end CoulombR12.PinMassDetails
