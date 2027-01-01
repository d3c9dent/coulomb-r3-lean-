import CoulombR12.PieceDetails.Windows
import CoulombR12.PieceDetails.Recover

/-! Injective coding by the root remainder and an ordered list of completed pieces, for arbitrary stamped trees. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

theorem encode (F : Finset (Sym2 V)) (g : ℕ) (hg : 0 < g)
    (s : Finset Graph) (hs : ∀ X ∈ s, X.1.sub.coe.IsAcyclic) :
    ∃ f : Graph → Graph × List Graph,
      Set.InjOn f ↑s ∧
      (∀ X ∈ s, Decomp X ((f X).1::(f X).2)) ∧
      (∀ X ∈ s, (f X).1 ∈ window F (Finset.range g)) ∧
      ∀ X ∈ s, ∀ J ∈ (f X).2, J ∈ window F (Finset.Icc g (2*g)) := by
  have get (X : Graph) : ∃ p : Graph × List Graph, X ∈ s →
      Decomp X (p.1::p.2) ∧ stampedRank F p.1.1 < g ∧
        ∀ J ∈ p.2, g ≤ stampedRank F J.1 ∧ stampedRank F J.1 ≤ 2*g := by
    by_cases hx : X ∈ s
    · obtain ⟨Y,L,z⟩ := decompose F g hg X (hs X hx)
      exact ⟨(Y,L),fun _ => z⟩
    · exact ⟨(X,[]),fun h => (hx h).elim⟩
  choose f h using get
  refine ⟨f,?_,fun X hx => (h X hx).1,?_,?_⟩
  · intro X hx Y hy eq
    have a := (h X hx).1
    rw [eq] at a
    exact recover a (h Y hy).1
  · intro X hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (h X hx).2.1⟩
  · intro X hx J hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ((h X hx).2.2 J hj)⟩

/-- All stamped tree families are allowed. The graph need not be flat. -/
theorem list_bound (F : Finset (Sym2 V)) (g : ℕ) (hg : 0 < g)
    (s : Finset Graph) (hs : ∀ X ∈ s, X.1.sub.coe.IsAcyclic)
    (W : Graph → ℝ) (hw : ∀ X, 0 ≤ W X)
    (small : ∑ j ∈ Finset.Icc g (2*g), rankSum F W j < 1) :
    ∃ L : Graph → List Graph, (∀ X ∈ s, Decomp X (L X)) ∧
      (∑ X ∈ s, ((L X).map W).prod) ≤
        (1+∑ j ∈ Finset.range g, rankSum F W j) *
          ∑' n : ℕ, (∑ j ∈ Finset.Icc g (2*g), rankSum F W j)^n := by
  obtain ⟨f,inj,h,lo,hi⟩ := encode F g hg s hs
  have hy := window_nonneg F (Finset.Icc g (2*g)) W hw
  rw [←window_sum] at small
  have z := ordered_bound hw _ _ small s f inj lo hi
  rw [window_sum,window_sum] at z
  refine ⟨fun X => (f X).1::(f X).2,h,z.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith)
    (tsum_nonneg fun i => pow_nonneg hy i)

end
end CoulombR12.PieceDetails
