import CoulombR12.InitialDetails.Radial

/-! Power domination outside the null velocity plane, with the support box of the actual initial law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

lemma nonzero : ∀ᵐ z : PhasePoint ∂volume, z.2 ≠ 0 := by
  rw [ae_iff]
  have e : {z : PhasePoint | ¬ z.2 ≠ 0} = (univ : Set R3) ×ˢ ({0} : Set R3) := by
    ext
    simp
  rw [e,Measure.volume_eq_prod,Measure.prod_prod]
  simp

lemma dominates (hp : 0 ≤ p) (hr : 1 ≤ R) (ha : 0 < A) (N : ℝ)
    (z : PhasePoint) (hz : z ∈ box R) (ne : z.2 ≠ 0) :
    Y N A z ^ p ≤ K A R ^ p * density p z := by
  have v : ‖z.2‖ ≤ R := by simpa [FreePin.ball] using hz.2
  have nn : 0 ≤ K A R := by unfold K; positivity
  refine (Real.rpow_le_rpow (y_nn ha N z) (majorant hr ha v ne) hp).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow nn (by positivity),exponent _ (norm_nonneg _),
    exponent _ (norm_nonneg _),mul_assoc]
  rfl

def moment (F : ExtendedBackground) (N A p : ℝ) (z : PhasePoint) : ℝ≥0∞ :=
  ENNReal.ofReal (energy F N A z ^ p)

lemma moment_meas (F : ExtendedBackground) (N A p : ℝ) : Measurable (moment F N A p) :=
  ((energy_meas F N A).pow_const p).ennreal_ofReal

theorem volume_bound (F : ExtendedBackground) (N : ℝ) (ha : 0 < A) (hp : 0 < p) :
    (∫⁻ z, moment F N A p z) ≤
      ENNReal.ofReal (K A (radius F) ^ p) *
        ∫⁻ z in box (radius F), ENNReal.ofReal (density p z) := by
  have m : Measurable (fun z => ENNReal.ofReal (density p z)) := by
    unfold density power
    fun_prop
  rw [← lintegral_indicator (box_meas _),← lintegral_const_mul _ (m.indicator (box_meas _))]
  apply lintegral_mono_ae
  filter_upwards [nonzero] with z ne
  by_cases hz : z ∈ box (radius F)
  · rw [moment,energy,indicator_of_mem hz,indicator_of_mem hz,←ENNReal.ofReal_mul
      (Real.rpow_nonneg (by unfold K; positivity) _)]
    exact ENNReal.ofReal_le_ofReal (dominates hp.le (radius_one F) ha N z hz ne)
  simp [moment,energy,hz,Real.zero_rpow hp.ne']

end
end CoulombR12.InitialDetails
