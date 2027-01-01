import CoulombR12.LevelDetails.Handshake

/-! The complete chain of inequalities through the number of leaves of the truncated tree, retaining its own degree excess. -/
open Function
open scoped BigOperators Classical
open CoulombR3
namespace CoulombR12.LevelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {z root x : V} {b : ℕ}
set_option synthInstance.maxSize 8192

def leaves (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) :=
  (ballV T z b).filter fun v => degree T z b v = 1

def excess (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) :=
  ∑ v ∈ ballV T z b, excessPos (degree T z b v)

theorem size (h : T.IsTree) (bp : 1 ≤ b) (r : b ≤ T.dist z root) :
    (leaves T z b).card = 2 + excess T z b := by
  rw [add_comm]
  exact (tree_excess_eq_leaves (ballV T z b) (total h z bp)
    (positive h bp r) (at_least_two h bp r)).symm

theorem excess_eq (h : T.IsTree) (z : V) (bp : 1 ≤ b) :
    excess T z b = ∑ v ∈ interiorV T z b, excessPos (T.degree v) := by
  rw [excess,union,Finset.sum_union (separated T z b)]
  have g : (∑ v ∈ treeLevel T z b, excessPos (degree T z b v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [leaf h bp hv]
    decide
  rw [g,add_zero]
  exact Finset.sum_congr rfl fun _ i => congrArg excessPos (full h i)

theorem levels (h : T.IsTree) (bp : 1 ≤ b) (r : b ≤ T.dist z root)
    (light : (∑ v ∈ interiorV T z b, excessPos (T.degree v)) ≤ 3) :
    1 ≤ (treeLevel T z b).card ∧ (treeLevel T z b).card ≤ (leaves T z b).card ∧
    (leaves T z b).card = 2 + excess T z b ∧ 2 + excess T z b ≤ 5 := by
  refine ⟨card_pos.mpr (treeLevel_nonempty_of_le T h z root b r),?_,size h bp r,?_⟩
  · apply Finset.card_le_card
    intro v hv
    apply mem_filter.mpr
    exact ⟨by rw [union];exact mem_union_right _ hv,leaf h bp hv⟩
  rw [excess_eq h z bp]
  omega

end
end CoulombR12.LevelDetails
