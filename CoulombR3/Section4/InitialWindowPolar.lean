import CoulombR3.Section4.InitialWindowCutoff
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


abbrev Sphere₂ := Metric.sphere (0:R3) 1
abbrev surface := (volume : Measure R3).toSphere

lemma surface_mass : surface.real univ = 4*Real.pi := by
  rw [surface,Measure.toSphere_real_apply_univ,unit_ball,
    show Module.finrank ℝ R3 = 3 by simp [R3] ]
  push_cast
  ring

lemma unit_norm (θ : Sphere₂) : ‖(θ:R3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property

lemma radial_norm (θ : Sphere₂) (h : 0 ≤ r) : ‖r • (θ:R3)‖ = r := by
  rw [norm_smul,Real.norm_of_nonneg h,unit_norm,mul_one]

lemma polar {h : R3 → R3} (i : Integrable h) :
    (∫ x, h x) = ∫ r in Ioi (0:ℝ), r^2 • ∫ θ : Sphere₂, h (r • (θ:R3)) ∂surface := by
  let e := homeomorphUnitSphereProd R3
  let f (z : Sphere₂ × Ioi (0:ℝ)) := h (z.2.val • (z.1:R3))
  have eq : f ∘ e = (h ∘ (Subtype.val : ({(0:R3)}ᶜ : Set R3) → R3)) := by
    ext x
    simp only [Function.comp_apply,f,← homeomorphUnitSphereProd_symm_apply_coe,e,
      Homeomorph.symm_apply_apply]
  have u := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  have j := (u.integrable_comp_emb (g:=f) e.measurableEmbedding).mp (by
    rw [eq,← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact i.integrableOn)
  have a := u.integral_comp e.measurableEmbedding f
  change (∫ x, (f ∘ e) x ∂Measure.comap Subtype.val volume) = _ at a
  rw [eq] at a
  simp only [Function.comp_apply,integral_subtype_comap (measurableSet_singleton _).compl,
    restrict_compl_singleton] at a
  rw [a,integral_prod_symm f j]
  simp only [f,Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r ^ (Module.finrank ℝ R3 - 1)) •
        ∫ θ : Sphere₂, h (r • (θ:R3)) ∂surface)]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),
      show Module.finrank ℝ R3 = 3 by simp [R3] ]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

end
end CoulombR3.Section4.InitialWindow
