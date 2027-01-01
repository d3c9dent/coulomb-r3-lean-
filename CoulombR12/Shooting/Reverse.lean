import CoulombR12.Shooting.Symplectic

/-! The two shooting blocks have equal rank, including endpoint flights. -/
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

lemma orthogonal (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (u : blockB P a b z ξ = 0) (w : R3) :
    ⟪blockB P a b z w,speed P a b z ξ⟫ = 0 := by
  have h := symplectic P ha hb z (0,w) (0,ξ)
  rw [velocity,velocity,u] at h
  simpa [roughSymplectic] using h

lemma nonzero (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (u : blockB P a b z ξ = 0) (ne : ξ ≠ 0) : speed P a b z ξ ≠ 0 := by
  intro e
  have h := inverse P ha hb z (0,ξ)
  rw [velocity,u,e,show ((0,0):PhasePoint) = 0 from rfl,map_zero] at h
  exact ne (congrArg Prod.snd h.symm)

lemma pairing (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (v w : R3) :
    ⟪blockB P a b z v,w⟫ = -⟪v,blockB P b a (P.move a b z) w⟫ := by
  have f := symplectic P ha hb z (0,v) (dFlow P b a (P.move a b z) (0,w))
  have g := inverse P hb ha (P.move a b z) (0,w)
  rw [P.move_comp ha hb ha,P.move_self ha] at g
  rw [g,velocity,velocity] at f
  simpa [roughSymplectic] using f

lemma transpose (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (z : PhasePoint) :
    (blockB P a b z).toLinearMap.adjoint =
      -(blockB P b a (P.move a b z)).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right,LinearMap.neg_apply,inner_neg_right]
  exact pairing P ha hb z v w

def rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] R3) :=
  Module.finrank ℝ A.toLinearMap.range

theorem rank_reverse (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (z : PhasePoint) :
    rank (blockB P b a (P.move a b z)) = rank (blockB P a b z) := by
  have h := LinearMap.finrank_range_adjoint (blockB P a b z).toLinearMap
  rw [transpose P ha hb z,LinearMap.range_neg] at h
  exact h

end
end CoulombR12.Shooting
