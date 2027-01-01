import CoulombR12.Returns.Flights

/-! Triangular Jacobians for independent characteristics, Introduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntroChain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {T s t : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- The derivative of (x,y) ↦ (f(x), g(y) − h(x)) has a free
off-diagonal block, irrespective of the two observation times. -/
theorem triangular {f : X → X} {g : Y → Y} {h : X → Y}
    {M : X →L[ℝ] X} {N : Y →L[ℝ] Y} {P : X →L[ℝ] Y}
    (z : X × Y) (a : HasFDerivAt f M z.1) (b : HasFDerivAt g N z.2)
    (c : HasFDerivAt h P z.1) :
    ∃ D : X × Y →L[ℝ] X × Y,
      HasFDerivAt (fun w : X × Y => (f w.1,g w.2 - h w.1)) D z ∧ D.det = M.det * N.det := by
  let D := (M.comp (ContinuousLinearMap.fst ℝ X Y)).prod
    (N.comp (ContinuousLinearMap.snd ℝ X Y) - P.comp (ContinuousLinearMap.fst ℝ X Y))
  refine ⟨D,(a.comp z (hasFDerivAt_fst (𝕜:=ℝ))).prodMk
    ((b.comp z (hasFDerivAt_snd (𝕜:=ℝ))).sub (c.comp z (hasFDerivAt_fst (𝕜:=ℝ)))),?_⟩
  let u := Module.finBasis ℝ X
  let v := Module.finBasis ℝ Y
  have a₁ : LinearMap.fst ℝ X Y ∘ₗ D.toLinearMap ∘ₗ LinearMap.inl ℝ X Y = M.toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have a₂ : LinearMap.fst ℝ X Y ∘ₗ D.toLinearMap ∘ₗ LinearMap.inr ℝ X Y = 0 := by
    apply LinearMap.ext
    intro y
    simp [D]
  have a₃ : LinearMap.snd ℝ X Y ∘ₗ D.toLinearMap ∘ₗ LinearMap.inr ℝ X Y = N.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp [D]
  simp only [ContinuousLinearMap.det]
  rw [← LinearMap.det_toMatrix (u.prod v),LinearMap.toMatrix_prod_eq_fromBlocks,a₁,a₂,a₃,
    map_zero,Matrix.det_fromBlocks_zero₁₂,LinearMap.det_toMatrix,LinearMap.det_toMatrix]

/-- Unit absolute determinant for the full phase flow, in either direction. -/
theorem phase_det (P : Density T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ∃ D : PhasePoint →L[ℝ] PhasePoint, HasFDerivAt (P.move s t) D z ∧ |D.det| = 1 := by
  rw [show P.move s t = fun z => (Window.trajectories P hs).atPhase z t from funext (P.move_eq hs ht)]
  apply (Window.canonical P).flow_det hs ht (g:=fun _ => 0) integrableOn_zero _ z
  intro r hr x u v
  simpa [Window.canonical,RoughFieldData.extend,hr] using P.sym r hr x u v

end
end CoulombR12.IntroChain
