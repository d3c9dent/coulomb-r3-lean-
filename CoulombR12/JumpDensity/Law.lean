import CoulombR12.JumpDensity.Rotation
import CoulombR12.JumpDensity.Shell

/-! A normalized independent radial increase gives exactly the indicated density, as an equality of measures. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Rotation (SO haar matrix)
open ScatteringLaw (act average profile axis axis_unit)
variable {r δ η s t C K a N : ℝ} {f : R3 → ℝ≥0∞} {j x : R3}
set_option synthInstance.maxSize 8192

def radial (η : ℝ) := ENNReal.ofReal η⁻¹ • volume.restrict (Icc 0 η)

lemma normalized (hp : 0 < η) : IsProbabilityMeasure (radial η) := by
  constructor
  rw [radial,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

def joint (η : ℝ) := (radial η).prod haar

lemma independent (hp : 0 < η) : IsProbabilityMeasure (joint η) := by
  have := normalized hp
  unfold joint
  infer_instance

lemma shift (F : ℝ → ℝ≥0∞) (m : Measurable F) (r η : ℝ) :
    (∫⁻ t in Icc 0 η, F (r+t)) = ∫⁻ t in Icc r (r+η), F t := by
  have q := (measurePreserving_add_left volume r).restrict_preimage
    (measurableSet_Icc (a:=r) (b:=r+η))
  have e : (fun x => r + x) ⁻¹' Icc r (r+η) = Icc 0 η := by
    ext x
    simp only [mem_preimage,mem_Icc,le_add_iff_nonneg_right,add_le_add_iff_left]
  rw [e] at q
  exact q.lintegral_comp m

theorem exact_integral (p : 0 < ‖j‖) (hp : 0 < η) (m : Measurable f) :
    (∫⁻ u : ℝ × SO, f (enlarge j u.1 u.2) ∂joint η) = ∫⁻ x, shell ‖j‖ η ‖x‖ * f x := by
  have := normalized hp
  rw [joint,lintegral_prod (fun u : ℝ × SO => f (enlarge j u.1 u.2))
    (m.comp (enlarged_m j)).aemeasurable,radial,lintegral_smul_measure,smul_eq_mul,
    shell_int p hp m,←shift _ (ScatteringLaw.prof_meas m)]
  apply congrArg (ENNReal.ofReal η⁻¹ * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  exact spherical p ha.1 m

theorem law (p : 0 < ‖j‖) (hp : 0 < η) :
    (joint η).map (fun u => enlarge j u.1 u.2) =
      volume.withDensity (fun x : R3 => shell ‖j‖ η ‖x‖) := by
  ext E hE
  rw [Measure.map_apply (enlarged_m j) hE,withDensity_apply _ hE]
  have e := exact_integral p hp (f:=E.indicator (fun _ => 1)) (measurable_const.indicator hE)
  rw [←setLIntegral_one,←lintegral_indicator (hE.preimage (enlarged_m j)),←lintegral_indicator hE]
  refine e.trans (lintegral_congr ?_)
  intro x
  by_cases hx : x ∈ E <;> simp [hx]

end
end CoulombR12.JumpDensity
