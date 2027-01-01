import CoulombR12.RemovalDetails.Account
import CoulombR12.SeedDetails.Bridges

/-! Every internal restored bridge and every internal chord pays a different place in the core list. -/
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

variable {w : Coordinates.Range}
open Specification (insideCost count_inside omitted_if chord_image)
open FirstEquality (mapped_edges)

lemma core_mem (a : Specification.Route w H) {e : Sym2 H.verts}
    (he : e ∈ H.coe.edgeSet) (no : e ∉ a.q.order.forest.edgeSet) (m : e ∈ a.J.edgeSet) :
    e ∈ a.q.order.π.core := by
  exact (Finset.mem_union.mp (omitted_if he no)).resolve_left (fun l => a.lengths.off _ l m)

theorem core_split (a : Specification.Route w H) :
    insideCost a.q a.J + graphNullity a.J.coe ≤ a.q.order.π.core.card := by
  let L := Finset.univ.filter fun j : TreeVolume.Ed a.q => lost a.q j ∧ j.val ∈ a.J.edgeSet
  let C := chords a.q ∩ Reduction.edges a.J
  have u : L.image Subtype.val ⊆ a.q.order.π.core := by
    intro e m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨_,t,r⟩ := Finset.mem_filter.mp h
    exact core_mem a (edgeSet_mono a.span j.property) t r
  have v : C ⊆ a.q.order.π.core := by
    intro e m
    obtain ⟨x,y⟩ := Finset.mem_inter.mp m
    obtain ⟨b,c⟩ := mem_chords.mp x
    exact core_mem a b (fun h => c (edgeSet_mono a.sub h)) ((Set.Finite.mem_toFinset _).mp y)
  have d : Disjoint (L.image Subtype.val) C := by
    rw [Finset.disjoint_left]
    rintro _ m h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    exact (mem_chords.mp (Finset.mem_inter.mp h).1).2 j.property
  have z := count_inside a.tree a.held a.conn
  rw [chord_image,mapped_edges,←Finset.image_inter _ _ (embed_inj H),
    Finset.card_image_of_injective _ (embed_inj H)] at z
  have h := Finset.card_le_card (Finset.union_subset u v)
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ Subtype.val_injective] at h
  rw [←z]
  exact h

def Sharp (a : Specification.Route w H) :=
  a.q.order.π.core.card ≤ 2*graphNullity a.J.coe - 1

theorem internal_bridges (a : Specification.Route w H) (b : Sharp a) :
    insideCost a.q a.J ≤ graphNullity a.J.coe - 1 := by
  have h := (core_split a).trans b
  omega

theorem total_bridges (a : Specification.Route w H) (b : Sharp a) :
    bridges a.q ≤ graphNullity H.coe := by
  have h := internal_bridges a b
  have p := SeedDetails.split a
  have q := SeedDetails.exterior a
  have t := Specification.outer_count a.span a.tree a.held a.conn
  omega

end
end CoulombR12.RemovalDetails
