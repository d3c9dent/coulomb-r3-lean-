import CoulombR3.Section4.EnergyDerivative
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


def current (B : ExtendedBackground) (t : ℝ) (x : R3) := ∫ v : R3, B.f t (x,v) • v

lemma current_int (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun v : R3 => B.f t (x,v) • v) := by
  refine ((fibre_int ht x).mul_const B.C0).mono'
    (((B.hf_meas t).comp measurable_prodMk_left).smul measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  by_cases h : B.f t (x,v) = 0
  · simp [h]
  have b : ‖x‖+‖v‖ ≤ B.C0 := B.hf_support t ht (x,v) h
  rw [norm_smul,Real.norm_of_nonneg (B.hf_nonneg _ ht _)]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (B.hf_nonneg _ ht _)

lemma field_integral (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    powerF G.extended t = ∫ x, ⟪G.extended.E t x,current G.extended t x⟫ := by
  let B := G.extended
  have e : Measurable (uncurry B.E) := G.field.measurable_value
  have m : Measurable (fieldPower B t) :=
    measurable_snd.inner (e.comp (measurable_const.prodMk measurable_fst))
  have i : Integrable (fieldPower B t) (law B t) :=
    ((law_flow (B:=B) ht).integrable_comp m.aestronglyMeasurable).mp (power_fibre G ht)
  have d := (B.hf_meas t).ennreal_ofReal
  have v := (integrable_withDensity_iff_integrable_smul' d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp i
  change (∫ z, fieldPower B t z ∂law B t) = _
  rw [law,phaseDensity,integral_withDensity_eq_integral_toReal_smul d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),Measure.volume_eq_prod,integral_prod _ v]
  apply integral_congr_ae
  filter_upwards with x
  change _ = ⟪B.E t x,∫ y : R3, B.f t (x,y) • y⟫
  rw [←integral_inner (current_int (B:=B) ht x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _),smul_eq_mul,real_inner_smul_right,
    fieldPower,real_inner_comm]

end
end CoulombR3.Section4.Energy
