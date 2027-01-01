import CoulombR12.InterpolationDetails.Price

/-! Restore the bounded initial-position factor even at the clipped endpoint Q=1. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

theorem position (x : History D w b₀ Λ d M P) (i : Fin n) : ‖P.x i 0‖ ≤ B.C0 := by
  obtain ⟨Ω,me,S,ω,s,C,h⟩ := x.actual
  let G := bulkStrongGraph P B.T b₀.A w.β
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G i
  have hi : i ∈ U := Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,show G.Reachable i i from .refl _⟩)
  obtain ⟨k,f,Y,_,_,labels,_,_,_,_,eq,_,_,_,pos,_⟩ := h.bulk.2.1 U ⟨i,i,rfl⟩
  obtain ⟨j,rfl⟩ := (labels i).mp hi
  rw [←pos j 0 (left_mem_Icc.mpr h.physical.1),←eq]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (Y.hinit_xv j)

theorem start (x : History D w b₀ Λ d M P) (p : LocalEdge P) :
    P.r p.left p.right 0 ≤ 2*B.C0*p.initialScale := by
  have z := x.data.setup.pos p
  have le : p.initialScale ≤ 1 := min_le_left ..
  rcases le.eq_or_lt with e|e
  · rw [e,mul_one]
    exact (norm_sub_le ..).trans (by linarith [position x p.left,position x p.right])
  have low : P.r p.left p.right 0 ≤ p.initialScale := by
    unfold LocalEdge.initialScale GroupSystem.qScale at e ⊢
    rw [min_eq_right (lt_of_not_ge (fun g => e.not_ge (le_min le_rfl g))).le]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  exact low.trans (le_mul_of_one_le_left z.le (by linarith [B.hC0]))

end
end CoulombR12.InterpolationDetails
