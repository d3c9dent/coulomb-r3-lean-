import CoulombR3.Section2.RoughVelocity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The exact three-dimensional inverse-speed integral on a centered ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityCap
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {r : ℝ}

lemma radial (p : 0 ≤ r) :
    (∫ t : ℝ in Ioi 0, t^2 * (Iic r).indicator (fun v : ℝ => v⁻¹) t) = r^2/2 := by
  calc
    _ = ∫ t : ℝ in Ioi 0, (Iic r).indicator (fun v : ℝ => v) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h : 0 < t := ht
      by_cases m : t ∈ Iic r
      · rw [indicator_of_mem m,indicator_of_mem m]
        field_simp
      rw [indicator_of_notMem m,indicator_of_notMem m,mul_zero]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le p,integral_id]
      ring

/-- The centered ball attains the claimed constant, for all r ≥ 0. -/
theorem central (p : 0 ≤ r) :
    (∫ x in closedBall (0:R3) r, ‖x‖⁻¹) = 2 * Real.pi * r^2 := by
  have d : Module.finrank ℝ R3 = 3 := by simp [R3,finrank_euclideanSpace]
  have v : (volume : Measure R3).real (ball 0 1) = Real.pi*4/3 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  calc
    _ = ∫ x : R3, (Iic r).indicator (fun v : ℝ => v⁻¹) ‖x‖ := by
      rw [← integral_indicator measurableSet_closedBall]
      apply integral_congr_ae
      filter_upwards with x
      simp only [indicator,mem_closedBall,dist_zero_right,mem_Iic]
    _ = _ := by
      rw [integral_fun_norm_addHaar (volume : Measure R3)
        ((Iic r).indicator (fun v : ℝ => v⁻¹)),d,v]
      simp only [Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,radial p]
      push_cast
      ring

end
end CoulombR12.VelocityCap
