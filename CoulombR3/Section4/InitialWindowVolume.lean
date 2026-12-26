import CoulombR3.Section4.MeanFieldLocal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


lemma unit_ball :
    volume.real (Metric.ball (0:R3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  ring

def ballVol (R : ℝ) := (4*Real.pi/3)*R^3

lemma ball_measure (hr : 0 ≤ R) :
    volume.real (closedBall (0:R3) R) = ballVol R := by
  rw [volume_real_closedBall_R3 _ hr,mul_comm]
  exact congrArg (fun s => s * R^3) unit_ball

lemma polar_unit :
    (∫ y : R3 in Metric.ball 0 1, ‖coulombK y‖) = 4*Real.pi := by
  let g := (Iio (1:ℝ)).indicator (fun r => (r^2)⁻¹)
  have e : (Metric.ball (0:R3) 1).indicator (fun y => ‖coulombK y‖) =
      fun x => g ‖x‖ := by
    ext x
    simp only [indicator,g,mem_ball_zero_iff,mem_Iio,norm_coulombK]
  rw [← integral_indicator measurableSet_ball,e,integral_fun_norm_addHaar,unit_ball,
    show Module.finrank ℝ R3 = 3 by simp [R3] ]
  have h : (∫ y in Ioi (0:ℝ), y^(3-1:ℕ) • g y) = 1 := by
    have u : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0), y^(3-1:ℕ) • g y =
        (Iio (1:ℝ)).indicator (fun _ => (1:ℝ)) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have ne : y ≠ 0 := (show 0 < y from hy).ne'
      by_cases j : y ∈ Iio (1:ℝ)
      · simp [g,j,smul_eq_mul,ne]
      · simp [g,j]
    rw [integral_congr_ae u,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio,
      setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    norm_num
  rw [h,smul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

end
end CoulombR3.Section4.InitialWindow
