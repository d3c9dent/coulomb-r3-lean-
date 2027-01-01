import CoulombR12.Seeds.Choice

/-! Exterior restored edges and exterior chords consume disjoint deletions from the same list. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SeedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open TreeVolume (Ed Times bridges lost label)
open FirstEquality (omitted chords mem_chords mapped_edges)
open Specification (insideCost omitted_if chord_image outer_count)
variable {n : ℕ} {H : Full n} {w : Coordinates.Range} {a₀ : Specification.Route w H}

def external (a₀ : Specification.Route w H) :=
  (Finset.univ.filter (lost a₀.q)).filter fun e => e.val ∉ a₀.J.edgeSet

def complement (a₀ : Specification.Route w H) :=
  chords a₀.q \ Reduction.edges a₀.J

theorem split (a₀ : Specification.Route w H) :
    insideCost a₀.q a₀.J + (external a₀).card = bridges a₀.q := by
  unfold insideCost external bridges
  rw [← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not ..

theorem count (a₀ : Specification.Route w H) :
    (complement a₀).card = (Specification.extra a₀.q a₀.J).card := by
  rw [Specification.extra,chord_image,mapped_edges,←Finset.image_sdiff _ _ (embed_inj H),
    Finset.card_image_of_injective _ (embed_inj H)]
  rfl

theorem separate (a₀ : Specification.Route w H) :
    Disjoint (complement a₀) ((external a₀).image Subtype.val) := by
  rw [Finset.disjoint_left]
  rintro _ h m
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
  exact (mem_chords.mp (Finset.mem_sdiff.mp h).1).2 j.property

theorem deleted (a₀ : Specification.Route w H) :
    complement a₀ ∪ (external a₀).image Subtype.val ⊆ covered a₀.q.order.π.outside := by
  intro e t
  have b : e ∈ a₀.q.order.π.omitted ∧ e ∉ a₀.J.edgeSet := by
    rcases Finset.mem_union.mp t with h | h
    · obtain ⟨m,r⟩ := Finset.mem_sdiff.mp h
      obtain ⟨p,q⟩ := mem_chords.mp m
      exact ⟨omitted_if p (fun l => q (SimpleGraph.edgeSet_mono a₀.sub l)),
        fun l => r ((Set.Finite.mem_toFinset _).mpr l)⟩
    obtain ⟨j,v,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,u⟩ := Finset.mem_filter.mp v
    exact ⟨omitted_if (SimpleGraph.edgeSet_mono a₀.span j.property) (Finset.mem_filter.mp i).2,u⟩
  exact (Finset.mem_union.mp b.1).resolve_right (fun l => b.2 (a₀.lengths.core _ l))

theorem exterior (a₀ : Specification.Route w H) :
    (external a₀).card ≤ (Specification.extra a₀.q a₀.J).card := by
  have h := Finset.card_le_card (deleted a₀)
  rw [Finset.card_union_of_disjoint (separate a₀),Finset.card_image_of_injective _ Subtype.val_injective,
    count] at h
  have e := outer_count a₀.span a₀.tree a₀.held a₀.conn
  have r := a₀.lengths.outer
  omega

theorem restored (a₀ : Specification.Route w H) :
    bridges a₀.q - insideCost a₀.q a₀.J ≤ (Specification.extra a₀.q a₀.J).card ∧
    (Specification.extra a₀.q a₀.J).card ≤ Seeds.extra a₀ ∧ Seeds.extra a₀ < w.g := by
  rw [←split a₀,Nat.add_sub_cancel_left]
  exact ⟨exterior a₀,Nat.le_add_right _ _,a₀.scant⟩

end
end CoulombR12.SeedDetails
