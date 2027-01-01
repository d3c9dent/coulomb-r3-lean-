import CoulombR12.Directional.Infimum
import CoulombR12.Exceptional.Minors

/-! Radial integration in three dimensions, along each ray first. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Gauss
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho Sphere₂ surface surface_mass unit_norm radial_norm)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
set_option synthInstance.maxSize 8192

/-- Polar integration with the ray integral on the inside. -/
theorem polar {h : R3 → ℝ} (i : Integrable h) :
    (∫ x, h x) = ∫ θ : Sphere₂, (∫ r in Ioi (0:ℝ), r^2 * h (r • (θ:R3))) ∂surface := by
  let e := homeomorphUnitSphereProd R3
  let f (z : Sphere₂ × Ioi (0:ℝ)) := h (z.2.val • (z.1:R3))
  have eq : f ∘ e = (h ∘ (Subtype.val : ({(0:R3)}ᶜ : Set R3) → R3)) := by
    funext x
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
  rw [a,integral_prod f j]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  simp only [f,Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r ^ (Module.finrank ℝ R3 - 1)) • h (r • (θ:R3)))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),
      show Module.finrank ℝ R3 = 3 by simp [R3],smul_eq_mul]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

end
end CoulombR12.Gauss
