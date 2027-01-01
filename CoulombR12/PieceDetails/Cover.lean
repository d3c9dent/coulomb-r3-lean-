import CoulombR12.PieceDetails.Split

/-! Conservation of every count and product when merging the open remainders at a vertex. -/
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

abbrev Parts (V : Type*) := List (Finset (Sym2 V))

/-- Exact conservation for every edge count and weight. -/
structure Covers (A : Finset (Sym2 V)) (L : Parts V) : Prop where
  sub : ∀ U ∈ L, U ⊆ A
  count : ∀ f : Sym2 V → ℕ, ∑ e ∈ A, f e = (L.map fun U => ∑ e ∈ U, f e).sum
  weight : ∀ f : Sym2 V → ℝ, ∏ e ∈ A, f e = (L.map fun U => ∏ e ∈ U, f e).prod

variable {S T : Finset (Sym2 V)} {L M : Parts V}

lemma singleton (A : Finset (Sym2 V)) : Covers A [A] := by
  constructor <;> simp

lemma reset (h : Covers A L) : Covers A (∅::L) := by
  refine ⟨?_,?_,?_⟩
  · simpa using h.sub
  · simpa using h.count
  · simpa using h.weight

theorem merge (hc : Covers C (S::L)) (hd : Covers D (T::M))
    (dis : Disjoint C D) {e : Sym2 V} (ne : e ∉ C ∪ D) :
    Covers (insert e (C ∪ D)) ((insert e (S ∪ T))::(L++M)) := by
  have a : S ⊆ C := hc.sub _ (by simp)
  have b : T ⊆ D := hd.sub _ (by simp)
  have h := Finset.union_subset_union a b
  have q := Disjoint.mono a b dis
  have p : e ∉ S ∪ T := fun he => ne (h he)
  constructor
  · intro U hu
    rcases List.mem_cons.mp hu with rfl|hr
    · exact Finset.insert_subset_insert e h
    · rcases List.mem_append.mp hr with u|u
      · exact ((hc.sub _ (List.mem_cons_of_mem _ u)).trans Finset.subset_union_left).trans
          (Finset.subset_insert _ _)
      · exact ((hd.sub _ (List.mem_cons_of_mem _ u)).trans Finset.subset_union_right).trans
          (Finset.subset_insert _ _)
  · intro f
    simp only [Finset.sum_insert ne,Finset.sum_union dis,hc.count f,hd.count f,
      List.map_cons,List.sum_cons,List.map_append,List.sum_append,Finset.sum_insert p,
      Finset.sum_union q]
    ac_rfl
  · intro f
    simp only [Finset.prod_insert ne,Finset.prod_union dis,hc.weight f,hd.weight f,
      List.map_cons,List.prod_cons,List.map_append,List.prod_append,Finset.prod_insert p,
      Finset.prod_union q]
    ac_rfl

end
end CoulombR12.PieceDetails
