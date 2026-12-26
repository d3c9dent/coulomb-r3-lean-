import CoulombR3.Section4.InitialWindowTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

/-- Convert the usual unit-mass hypothesis to the product-law input of the proof. -/
lemma probability_of_mass {f : PhasePoint → ℝ} (nn : ∀ z, 0 ≤ f z)
    (one : (∫ z, f z) = 1) : IsProbabilityMeasure (phaseDensity f) := by
  have h := Integrable.of_integral_ne_zero (by rw [one]; norm_num : (∫ z, f z) ≠ 0)
  constructor
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall nn),one,ENNReal.ofReal_one]

def spatial (g : PhasePoint → ℝ) : Measure R3 :=
  volume.withDensity (fun x => ENNReal.ofReal (rho g x))

lemma position_law (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving Prod.fst (phaseDensity (P.f t)) (spatial (P.f t)) := by
  have a := (P.jet.slice ht).measurable.ennreal_ofReal
  have e (g : R3 → ℝ≥0∞) (m : Measurable g) :
      (∫⁻ x, g x ∂(phaseDensity (P.f t)).map Prod.fst) =
        ∫⁻ x, ENNReal.ofReal (rho (P.f t) x)*g x := by
    have a₁ : Measurable (fun z : PhasePoint => g z.1) := m.comp measurable_fst
    rw [lintegral_map m measurable_fst,phaseDensity,
      lintegral_withDensity_eq_lintegral_mul _ a a₁,
      Measure.volume_eq_prod R3 R3,lintegral_prod _ (a.mul a₁).aemeasurable]
    apply lintegral_congr
    intro x
    have b : Measurable (fun v : R3 => ENNReal.ofReal (P.f t (x,v))) :=
      a.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ v : R3, ENNReal.ofReal (P.f t (x,v)) * g x) = _
    rw [lintegral_mul_const _ b,rho,ofReal_integral_eq_lintegral_ofReal (velocity_int P ht x)
      (Eventually.of_forall fun v => P.nonneg t ht (x,v))]
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [← lintegral_indicator_one hs,e (s.indicator 1) (measurable_const.indicator hs),spatial,
    withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [h]

lemma weighted_integral {f g : X → ℝ} (m : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (hi : Integrable g (μ.withDensity fun x => ENNReal.ofReal (f x))) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) = ∫ x, f x * g x ∂μ := by
  have b : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have c := (integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal b).mp hi
  rw [integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal b]
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul] at c ⊢
  exact ⟨c,trivial⟩

end
end CoulombR3.Section4.Main
