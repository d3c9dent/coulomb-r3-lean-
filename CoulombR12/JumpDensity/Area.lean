import CoulombR12.ScatteringLaw.Disintegrate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Polar integration with the full surface area, in dimension three. -/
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

lemma sphere_area : ScatteringLaw.area = ENNReal.ofReal (4 * Real.pi) := by
  have d : Module.finrank ℝ R3 = 3 := by simp [R3,finrank_euclideanSpace]
  rw [ScatteringLaw.area,Measure.toSphere_apply_univ,d,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,show 4 * Real.pi = 3 * (Real.pi * 4 / 3) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

lemma prof_mul (b : ℝ → ℝ≥0∞) (m : Measurable f) (hn : 0 ≤ t) :
    profile (fun x => b ‖x‖ * f x) t = b t * profile f t := by
  have e (g : SO) : ‖act g (t • axis)‖ = t := by
    rw [LinearIsometryEquiv.norm_map,norm_smul,axis_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg hn]
  have mf : Measurable (fun g => f (act g (t • axis))) :=
    m.comp ((Rotation.orbit _).comp (show Measurable (fun g : SO => g⁻¹) from continuous_inv.measurable))
  unfold ScatteringLaw.profile ScatteringLaw.average
  simp_rw [e]
  rw [lintegral_const_mul _ mf]

lemma radial_int {b : ℝ → ℝ≥0∞} (mb : Measurable b) (m : Measurable f) :
    (∫⁻ x, b ‖x‖ * f x) = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (4 * Real.pi) *
      (ENNReal.ofReal (t^2) * (b t * profile f t)) := by
  have a : Measurable (fun x => b ‖x‖ * f x) := (mb.comp measurable_norm).mul m
  rw [← ScatteringLaw.prof_int a,ScatteringLaw.polar (ScatteringLaw.prof_meas a),
    sphere_area,←lintegral_const_mul _ (show Measurable
      (fun t : ℝ => ENNReal.ofReal (t^2) * profile (fun x => b ‖x‖ * f x) t)
      from Measurable.mul (by fun_prop) (ScatteringLaw.prof_meas a))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [prof_mul b m (le_of_lt ht)]

end
end CoulombR12.JumpDensity
