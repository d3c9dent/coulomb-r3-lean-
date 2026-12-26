import CoulombR3.Section4.EnergyMoment
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


def density (B : ExtendedBackground) (t : ℝ) (x : R3) := ∫ v, B.f t (x,v)
lemma density_meas (B : ExtendedBackground) (t : ℝ) : Measurable (density B t) :=
  (B.hf_meas t).stronglyMeasurable.integral_prod_right'.measurable

lemma density_nn (ht : t ∈ Icc 0 B.T) (x : R3) : 0 ≤ density B t x :=
  integral_nonneg (fun _ => B.hf_nonneg _ ht _)

lemma fibre_int (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun v => B.f t (x,v)) := by
  have h : Integrable ((Metric.closedBall (0:R3) B.C0).indicator (fun _ => B.Cf)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine h.mono' ((B.hf_meas t).comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (B.hf_nonneg _ ht _)]
  by_cases hv : B.f t (x,v) = 0
  · rw [hv];exact indicator_nonneg (fun _ _ => B.hCf.le) v
  have b : v ∈ Metric.closedBall (0:R3) B.C0 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have q : ‖x‖ + ‖v‖ ≤ B.C0 := B.hf_support t ht (x,v) hv
    linarith [norm_nonneg x]
  rw [indicator_of_mem b]
  exact B.hf_bound _ ht _

lemma spatial_density (ht : t ∈ Icc 0 B.T) :
    space B t = volume.withDensity (fun x => ENNReal.ofReal (density B t x)) := by
  ext E h
  rw [space,Measure.map_apply measurable_fst h,law,phaseDensity,
    withDensity_apply _ (measurable_fst h),withDensity_apply _ h]
  have e : (Prod.fst : PhasePoint → R3) ⁻¹' E = E ×ˢ (univ : Set R3) := by ext;simp
  rw [e,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ (B.hf_meas t).ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => (ofReal_integral_eq_lintegral_ofReal (fibre_int ht x)
    (Eventually.of_forall fun v => B.hf_nonneg _ ht (x,v))).symm

lemma kinetic_continuum (ht : t ∈ Icc 0 B.T) :
    kinF B t = (1/2:ℝ)*∫ z : PhasePoint, ‖z.2‖^2*B.f t z := by
  rw [kinF,law,phaseDensity,integral_withDensity_eq_integral_toReal_smul
    (B.hf_meas t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul,ENNReal.toReal_ofReal (B.hf_nonneg _ ht z),ke]
  ring

lemma potential_continuum (ht : t ∈ Icc 0 B.T) :
    potF B t = (1/2:ℝ)*∫ q : R3 × R3, density B t q.1*density B t q.2/‖q.1-q.2‖ := by
  have := prob ht
  let u : PhasePoint → R3 := Prod.fst
  have e : MeasurePreserving u (law B t) (space B t) := ⟨measurable_fst,rfl⟩
  have b := moved (e.prod e)
    (show Measurable (fun z : R3 × R3 => ‖z.1-z.2‖⁻¹) by fun_prop)
  change (∫ q, pe q.1 q.2 ∂twin B t) = _ at b
  have m := (density_meas B t).ennreal_ofReal
  have mp : Measurable (fun z : R3 × R3 =>
      ENNReal.ofReal (density B t z.1) * ENNReal.ofReal (density B t z.2)) :=
    (m.comp measurable_fst).mul (m.comp measurable_snd)
  rw [potF,b,spatial_density ht,prod_withDensity m m,← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul mp
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (density_nn ht _),smul_eq_mul,div_eq_mul_inv]

end
end CoulombR3.Section4.Energy
