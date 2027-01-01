import CoulombR12.Ordering.Paths
import CoulombR3.Section3.SeedRoute

/-! Restored edges and all chords are disjoint deletions, with exactly the nullity many chords. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RemovalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
open CoulombR3.Section1 CoulombR3.Section3
attribute [local instance high] Coordinates.Replay.liveEq

open CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Coordinates.Replay
open Coordinates.Range (Branch Mode Order)
open TreeVolume (bridges lost)
open FirstEquality (chords card_chords omitted mem_chords size_tree size_split)
variable {n : ℕ} {H : Full n} {q : Branch H} {J : H.coe.Subgraph}

theorem partition (sub : q.order.forest ≤ q.tree) (s : q.tree ≤ H.coe) :
    bridges q + (omitted q).card ≤ q.order.π.omitted.card := by
  let f := Finset.univ.filter (lost q)
  have a : f.image Subtype.val ⊆ q.order.π.omitted := by
    intro e m
    obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp m
    have no : j.val ∉ q.order.forest.edgeSet := (Finset.mem_filter.mp k).2
    rw [Order.forest,Plan.tree,edgeSet_deleteEdges] at no
    exact Classical.byContradiction fun c => no ⟨edgeSet_mono s j.2,c⟩
  have b : chords q ⊆ q.order.π.omitted := by
    intro e m
    obtain ⟨l,z⟩ := mem_chords.mp m
    by_contra g
    have k : e ∈ q.order.forest.edgeSet := by
      rw [Order.forest,Plan.tree,edgeSet_deleteEdges]; exact ⟨l,g⟩
    exact z (edgeSet_mono sub k)
  have d : Disjoint (f.image Subtype.val) (chords q) := by
    rw [Finset.disjoint_left]
    intro e m j
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
    exact (mem_chords.mp j).2 t.2
  have c := Finset.card_le_card (Finset.union_subset a b)
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ Subtype.val_injective,
    card_chords] at c
  exact c

theorem defect (s : q.tree ≤ H.coe) (tree : q.tree.IsTree) :
    graphNullity H.coe = (omitted q).card := by
  have eq := (size_tree tree).1
  have sz := size_split s tree
  rw [graphNullity,coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr
    (tree.connected.mono s),Nat.card_coe_set_eq]; omega

theorem account (sub : q.order.forest ≤ q.tree) (s : q.tree ≤ H.coe) (tree : q.tree.IsTree)
    (eq : q.order.π.omitted = q.deleted.toFinset) :
    bridges q + graphNullity H.coe ≤ q.deleted.length := by
  have h := partition sub s
  rw [eq,←defect s tree] at h
  exact h.trans (List.toFinset_card_le _)

theorem inside (J : H.coe.Subgraph) (q : Branch H) :
    Specification.insideCost q J ≤ bridges q := by
  exact Finset.card_le_card fun j m => by
    obtain ⟨h,l,_⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨h,l⟩

end
end CoulombR12.RemovalDetails
