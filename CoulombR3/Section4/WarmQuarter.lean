import CoulombR3.Section4.WarmAxes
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


open Rotation

lemma perpendicular (u : R3) : ∃ p q : R3, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
    ⟪u,p⟫ = 0 ∧ ⟪u,q⟫ = 0 ∧ ⟪q,p⟫ = 0 := by
  obtain ⟨g,h⟩ := Rotation.transitive u (‖u‖ • axis 0)
    (by rw [norm_smul,axis_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)])
  let f : R3 ≃ₗᵢ[ℝ] R3 := Unitary.linearIsometryEquiv g.val
  change f u = _ at h
  refine ⟨f.symm (axis 1), f.symm (axis 2),by simp,by simp,?_,?_,?_⟩
  · rw [← f.inner_map_eq_flip,h,real_inner_smul_left,axis_left,coordinate]
    norm_num
  · rw [← f.inner_map_eq_flip,h,real_inner_smul_left,axis_left,coordinate]
    norm_num
  · rw [f.symm.inner_map_map,axis_left,coordinate]
    norm_num

/-- A proper quarter turn around any prescribed direction. -/
theorem quarter_turn (u : R3) :
    ∃ g : Rotation.SO, matrix g u = u ∧ ∃ p : R3, matrix g (matrix g p) ≠ p := by
  obtain ⟨p,q,hp,hq,a,b,c⟩ := perpendicular u
  have ne : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have d : p-q ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,real_inner_self_eq_norm_sq,hp] at c
    norm_num at c
  let f := (ℝ ∙ (p-q))ᗮ.reflection
  let k := (ℝ ∙ p)ᗮ.reflection
  let g : Rotation.O := Unitary.linearIsometryEquiv.symm (f.trans k)
  have det : g.val.det = 1 := by
    change LinearMap.det (k.toLinearMap ∘ₗ f.toLinearMap) = 1
    rw [LinearMap.det_comp]
    unfold k f
    rw [Submodule.det_reflection,Submodule.det_reflection]
    rw [(ℝ ∙ p).orthogonal_orthogonal,(ℝ ∙ (p-q)).orthogonal_orthogonal,
      finrank_span_singleton ne,finrank_span_singleton d]
    norm_num
  have fu : f u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rw [inner_sub_right,a,b,sub_zero]))
  have ku : k u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr a)
  have fp : f p = q := Submodule.reflection_sub (hp.trans hq.symm)
  have fq : f q = p := by rw [← fp]; exact Submodule.reflection_involutive _ _
  have kq : k q = q := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr c)
  have kp : k p = -p := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  refine ⟨⟨g,det⟩,show k (f u) = u by rw [fu,ku],p,?_⟩
  change k (f (k (f p))) ≠ p
  rw [fp,kq,fq,kp]
  intro e
  have w : (2:ℝ) • p = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact e
  exact ne ((smul_eq_zero.mp w).resolve_left (by norm_num))

end
end CoulombR3.Section4.Warm
