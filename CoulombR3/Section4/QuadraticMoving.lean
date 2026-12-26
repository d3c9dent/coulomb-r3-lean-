import CoulombR3.Section4.QuadraticPlan
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


variable {g : X → Z} {k : Y → W} {F : Z → W → ℝ}

lemma move_cost_mem (h : Plan μ ν π) (mg : Measurable g) (mk : Measurable k)
    (mf : Measurable (uncurry F)) (hi : Integrable (fun p : X × Y => F (g p.1) (k p.2)) π) :
    (∫ p, F (g p.1) (k p.2) ∂π) ∈ costs F (μ.map g) (ν.map k) := by
  refine ⟨_,h.move mg mk,
    (integrable_map_measure mf.aestronglyMeasurable (mg.prodMap mk).aemeasurable).mpr hi,?_⟩
  exact (integral_map (mg.prodMap mk).aemeasurable mf.aestronglyMeasurable).symm

lemma move_cost (h : Plan μ ν π) (mg : Measurable g) (mk : Measurable k)
    (mf : Measurable (uncurry F)) (nf : ∀ z w, 0 ≤ F z w)
    (hi : Integrable (fun p : X × Y => F (g p.1) (k p.2)) π) :
    infCost F (μ.map g) (ν.map k) ≤ ∫ p, F (g p.1) (k p.2) ∂π := by
  refine csInf_le ⟨0,?_⟩ (move_cost_mem h mg mk mf hi)
  rintro _ ⟨p,_,_,rfl⟩
  exact integral_nonneg (fun _ => nf ..)

lemma costs_map [MeasurableEq Z] [MeasurableEq W] (μ : Measure X) (ν : Measure Y)
    {g' : Z → X} {k' : W → Y} (mg : Measurable g) (mk : Measurable k)
    (mg' : Measurable g') (mk' : Measurable k')
    (hg : LeftInverse g' g) (hk : LeftInverse k' k) (mf : Measurable (uncurry F)) :
    costs F (μ.map g) (ν.map k) = costs (fun i y => F (g i) (k y)) μ ν := by
  apply Subset.antisymm
  · rintro _ ⟨p,h,hi,rfl⟩
    have e := h.move mg' mk'
    rw [Measure.map_map mg' mg, Measure.map_map mk' mk, hg.comp_eq_id,hk.comp_eq_id,
      Measure.map_id,Measure.map_id] at e
    have l : ∀ᵐ z ∂μ.map g, g (g' z) = z := by
      apply (ae_map_iff mg.aemeasurable (measurableSet_eq_fun (mg.comp mg') measurable_id)).mpr
      exact Eventually.of_forall fun i => congrArg g (hg i)
    have r : ∀ᵐ z ∂ν.map k, k (k' z) = z := by
      apply (ae_map_iff mk.aemeasurable (measurableSet_eq_fun (mk.comp mk') measurable_id)).mpr
      exact Eventually.of_forall fun i => congrArg k (hk i)
    have eq : (uncurry F ∘ Prod.map g k) ∘ Prod.map g' k' =ᵐ[p] uncurry F := by
      filter_upwards [h.lift_left l,h.lift_right r] with z z₁ z₂
      exact congrArg₂ F z₁ z₂
    have m := (mf.comp (mg.prodMap mk)).aestronglyMeasurable (μ:=p.map (Prod.map g' k'))
    refine ⟨_,e,(integrable_map_measure m (mg'.prodMap mk').aemeasurable).mpr
      (hi.congr eq.symm),?_⟩
    exact (integral_congr_ae eq.symm).trans
      (integral_map (mg'.prodMap mk').aemeasurable m).symm
  rintro _ ⟨p,h,hi,rfl⟩
  exact move_cost_mem h mg mk mf hi

end
end CoulombR3.Section4.Quadratic
