import CoulombR3.Section4.WarmConditional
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


def position (I : Initial) : Measure R3 := (phaseDensity I.p).map Prod.fst

def fiber (I : Initial) (x : R3) : Measure R3 :=
  volume.withDensity (fun v => ENNReal.ofReal (conditional I x v))

lemma joint (I : Initial) {g : PhasePoint → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ z, g z ∂phaseDensity I.p) =
      ∫⁻ x : R3, ∫⁻ v : R3, ENNReal.ofReal (I.p (x,v)) * g (x,v) := by
  have p := I.smooth.continuous.measurable.ennreal_ofReal
  rw [phaseDensity,lintegral_withDensity_eq_lintegral_mul _ p m,Measure.volume_eq_prod R3 R3]
  exact lintegral_prod _ (p.mul m).aemeasurable

lemma position_integral (I : Initial) {g : R3 → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ x, g x ∂position I) = ∫⁻ x, ENNReal.ofReal (rho I.p x) * g x := by
  rw [position,lintegral_map m measurable_fst,joint I (g:=fun z => g z.1) (m.comp measurable_fst)]
  apply lintegral_congr
  intro x
  dsimp only
  rw [lintegral_mul_const _ ((slice_cont I x).measurable.ennreal_ofReal),
    rho,ofReal_integral_eq_lintegral_ofReal (slice_int I x)
      (Eventually.of_forall fun v => I.nn (x,v))]

lemma position_eq (I : Initial) :
    position I = volume.withDensity (fun x => ENNReal.ofReal (rho I.p x)) := by
  ext s hs
  rw [← lintegral_indicator_one hs,position_integral I (g:=s.indicator 1) (measurable_const.indicator hs),
    withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [h]

lemma fiber_probability (I : Initial) (h : 0 < rho I.p x₀) : IsProbabilityMeasure (fiber I x₀) := by
  constructor
  have i : Integrable (conditional I x₀) := (slice_int I x₀).div_const _
  rw [fiber,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall (conditional_nn _ _)),
    conditional_mass I h,ENNReal.ofReal_one]

theorem disintegrate (I : Initial) {g : PhasePoint → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ z, g z ∂phaseDensity I.p) =
      ∫⁻ x, ∫⁻ v, g (x,v) ∂fiber I x ∂position I := by
  have j (x : R3) : (∫⁻ v, g (x,v) ∂fiber I x) =
      ∫⁻ v, ENNReal.ofReal (conditional I x v)*g (x,v) :=
    lintegral_withDensity_eq_lintegral_mul _ (conditional_cont I x).measurable.ennreal_ofReal
      (m.comp (measurable_const.prodMk measurable_id))
  have p : Measurable (uncurry (conditional I)) :=
    I.smooth.continuous.measurable.div ((density_cont I).measurable.comp measurable_fst)
  simp_rw [j]
  rw [joint I m,position_integral I (p.ennreal_ofReal.mul m).lintegral_prod_right]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [factorization I,ENNReal.ofReal_mul (density_nn _ _),mul_assoc]

end
end CoulombR3.Section4.Warm
