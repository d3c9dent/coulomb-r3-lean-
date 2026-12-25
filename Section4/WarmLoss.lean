import CoulombR3.Section4.WarmVariance
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def penalty (I : Initial) (W : R3 → R3) (z : PhasePoint) :=
  I.p z * ‖z.2-W z.1‖^2

def loss (I : Initial) (W : R3 → R3) :=
  ∫⁻ z, ENNReal.ofReal (penalty I W z)

variable {W₀ : R3 → R3}

lemma penalty_nn (I : Initial) (W : R3 → R3) (z : PhasePoint) : 0 ≤ penalty I W z :=
  mul_nonneg (I.nn z) (sq_nonneg _)

lemma penalty_meas (I : Initial) (m : Measurable W₀) : Measurable (penalty I W₀) :=
  I.smooth.continuous.measurable.mul
    ((measurable_snd.sub (m.comp measurable_fst)).norm.pow_const 2)

lemma penalty_center (I : Initial) : Integrable (penalty I (center I)) := by
  have v := speed_nn I
  have i := I.smooth.continuous.integrable_of_hasCompactSupport (μ:=volume) I.compact
  refine (i.mul_const ((2*speed I)^2)).mono'
    (penalty_meas I (center_meas I)).aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (penalty_nn I _ _),penalty]
  by_cases h : I.p z = 0
  · rw [h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (I.nn z)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (speed_bound h) (center_bound _ _))

lemma loss_integral (I : Initial) (a : Integrable (penalty I W₀)) :
    loss I W₀ = ENNReal.ofReal (∫ z, penalty I W₀ z) :=
  (ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall (penalty_nn I W₀))).symm

lemma mean_square (I : Initial) (m : Measurable W₀) :
    loss I W₀ = ∫⁻ z, ENNReal.ofReal (‖z.2-W₀ z.1‖^2) ∂phaseDensity I.p := by
  rw [phaseDensity,lintegral_withDensity_eq_lintegral_mul _
    (g:=fun z : PhasePoint => ENNReal.ofReal (‖z.2-W₀ z.1‖^2)) I.smooth.continuous.measurable.ennreal_ofReal
    ((measurable_snd.sub (m.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro z
  exact ENNReal.ofReal_mul (I.nn z)

lemma loss_slices (I : Initial) (m : Measurable W₀) :
    loss I W₀ = ∫⁻ x, ENNReal.ofReal (localCost I x (W₀ x)) := by
  rw [loss,Measure.volume_eq_prod R3 R3,lintegral_prod _
    (penalty_meas I m).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  exact (ofReal_integral_eq_lintegral_ofReal (cost_int I x (W₀ x))
    (Eventually.of_forall fun v => penalty_nn I W₀ (x,v))).symm

lemma loss_ge (I : Initial) (m : Measurable W₀) : loss I (center I) ≤ loss I W₀ := by
  rw [loss_slices I (center_meas I),loss_slices I m]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  rw [variance I x (W₀ x)]
  exact le_add_of_nonneg_right (mul_nonneg (density_nn I x) (sq_nonneg _))

end
end CoulombR3.Section4.Warm
