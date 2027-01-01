import CoulombR12.Shooting.Jacobi

/-! Three independent observation directions at a zero, and quantitative slices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Shooting
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move

/-- Adjoin the observation-time column to a spatial differential. -/
def column {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] R3) (u : R3) : E × ℝ →L[ℝ] R3 :=
  A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight u)

@[simp] lemma column_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] R3) (u : R3) (y : E × ℝ) :
    column A u y = A y.1 + y.2 • u := rfl

lemma rank_column {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] R3) (u : R3) : rank A ≤ rank (column A u) := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,0),by simp⟩

theorem rank_gain (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : ξ ≠ 0) (u : blockB P a b z ξ = 0) :
    rank (blockB P a b z) < rank (column (blockB P a b z) (speed P a b z ξ)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),by simp⟩
  intro l
  have m : speed P a b z ξ ∈ (column (blockB P a b z) (speed P a b z ξ)).toLinearMap.range :=
    ⟨(0,1),by simp⟩
  obtain ⟨x,e⟩ := l m
  change blockB P a b z x = _ at e
  have h := orthogonal P ha hb u x
  rw [e] at h
  exact nonzero P ha hb u ne (inner_self_eq_zero.mp h)

theorem three_directions (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (m : 2 ≤ rank (blockB P a b z)) (ne : ξ ≠ 0) (u : blockB P a b z ξ = 0) :
    3 ≤ rank (column (blockB P a b z) (speed P a b z ξ)) :=
  m.trans_lt (rank_gain P ha hb ne u)

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directions (A : E →L[ℝ] R3) (h : Module.finrank ℝ U ≤ rank A) :
    ∃ (B : U →L[ℝ] E) (K : ℝ), 0 < K ∧ ∀ x, ‖x‖ ≤ K*‖A (B x)‖ := by
  let L := A.toLinearMap
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank ℝ U ≤ Module.finrank ℝ L.range from h)
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let B := (g.comp f).toContinuousLinearMap
  have i : Injective (L.comp B.toLinearMap) := by
    have s (x : U) : L.comp B.toLinearMap x = (f x).val :=
      congrArg Subtype.val (LinearMap.congr_fun hg (f x))
    intro x y e
    rw [s,s] at e
    exact hf (Subtype.ext e)
  obtain ⟨K,k,q⟩ := (L.comp B.toLinearMap).injective_iff_antilipschitz.mp i
  refine ⟨B,K,k,fun x => ?_⟩
  have e := q.le_mul_dist x 0
  rw [map_zero,dist_zero_right,dist_zero_right] at e
  exact e

end
end CoulombR12.Shooting
