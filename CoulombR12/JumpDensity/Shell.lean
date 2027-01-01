import CoulombR12.JumpDensity.Area

/-! The exact radial density in the shell and its uniform upper bound. -/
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

def shell (r η : ℝ) := (Icc r (r+η)).indicator
  (fun t => ENNReal.ofReal (4*Real.pi*t^2*η)⁻¹)

lemma shell_m (r η : ℝ) : Measurable (shell r η) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

lemma weight (tp : 0 < t) (hp : 0 < η) :
    ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (t^2) * ENNReal.ofReal (4*Real.pi*t^2*η)⁻¹) =
      ENNReal.ofReal η⁻¹ := by
  rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ t^2),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := Real.pi_pos
  field_simp

theorem shell_int (p : 0 < r) (hp : 0 < η) (m : Measurable f) :
    (∫⁻ x, shell r η ‖x‖ * f x) = ENNReal.ofReal η⁻¹ *
      ∫⁻ t in Icc r (r+η), profile f t := by
  rw [radial_int (shell_m _ _) m,←lintegral_const_mul _ (ScatteringLaw.prof_meas m)]
  have sub : Icc r (r+η) ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le p h.1
  have e : (volume.restrict (Ioi (0:ℝ))).restrict (Icc r (r+η)) =
      volume.restrict (Icc r (r+η)) := by
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr sub]
  conv => rhs; rw [←e,←lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Icc r (r+η)
  · rw [indicator_of_mem h,shell,indicator_of_mem h,←mul_assoc (ENNReal.ofReal (t^2)),
      ←mul_assoc,weight (p.trans_le h.1) hp]
  · rw [indicator_of_notMem h,shell,indicator_of_notMem h,zero_mul,mul_zero,mul_zero]

theorem bound (p : 0 < r) (hp : 0 < η) (t : ℝ) :
    shell r η t ≤ ENNReal.ofReal (4*Real.pi*r^2*η)⁻¹ := by
  by_cases h : t ∈ Icc r (r+η)
  · rw [shell,indicator_of_mem h]
    apply ENNReal.ofReal_le_ofReal
    have k := h.1
    gcongr
  rw [shell,indicator_of_notMem h]
  exact bot_le

end
end CoulombR12.JumpDensity
