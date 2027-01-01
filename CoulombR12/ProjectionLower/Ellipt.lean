import CoulombR12.ProjectionLower.Estimate

/-! Both inequalities in the projected ellipticity argument, uniformly over all launches. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ProjectionLower
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right adjoint_comp)
variable {T a t L : ℝ} {A B P : R3 →L[ℝ] R3} {Q : R3 →L[ℝ] PhasePoint}

/-- Uniform c₄ for all flights, including either time order, and the
c₄/2 consequence for a sufficiently small projected velocity block. -/
theorem ellipt (D : Density T) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ a ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ y : PhasePoint,
      let X := blockA D a t y
      let B := blockB D a t y
      (∀ z, c₄*‖z‖^2 ≤ ‖adjoint X z‖^2 + ‖adjoint B z‖^2) ∧
      ∀ P : R3 →L[ℝ] R3, adjoint P = P → (∀ z, P (P z) = P z) →
        ∀ z, (c₄-‖P.comp B‖^2)*⟪z,P z⟫ ≤ ⟪z,P (X (adjoint X (P z)))⟫ ∧
          (‖P.comp B‖^2 ≤ c₄/2 →
            (c₄/2)*⟪z,P z⟫ ≤ ⟪z,P (X (adjoint X (P z)))⟫) := by
  have hp := growth_pos D
  refine ⟨1/(2*growth D^2),by positivity,?_⟩
  intro a ha t ht y
  obtain ⟨Q,h⟩ := inverse_blocks D ha ht y (le_refl _)
  refine ⟨lower h hp,?_⟩
  intro P self idem z
  have v := projected h hp self idem z
  refine ⟨v,fun k => le_trans ?_ v⟩
  have u : ⟪z,P z⟫ = ‖P z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← self,adjoint_inner_left,self,idem]
  rw [u]
  exact mul_le_mul_of_nonneg_right (by linarith only [k]) (sq_nonneg _)

end
end CoulombR12.ProjectionLower
