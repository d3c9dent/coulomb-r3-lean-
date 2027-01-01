import CoulombR12.PieceDetails.Graph

/-! Decompose a stamped tree into a low-rank remainder and a list with ranks in [g,2g]. -/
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

abbrev edgeList (J : Graph) := CoulombR3.Section2.edgeFinset J.1

/-- A stamped decomposition preserves its edge multiplicities, its edge
products and all stamps of its input. -/
def Decomp (X : Graph) (L : List Graph) : Prop :=
  (∀ Y ∈ L, Y.1 ≤ X.1) ∧ Covers (edgeList X) (L.map edgeList)

theorem rank (F : Finset (Sym2 V)) (X : Graph) (acyc : X.1.sub.coe.IsAcyclic) :
    stampedRank F X.1 = mass F (edgeList X) := by
  rw [stampedRank_eq_cycleRank_add F X]
  have ct := acyc.ncard_edgeSet_add_card_connectedComponent
  rw [card_connectedComponent_eq_one_iff.mpr X.2.coe,coe_edgeSet_ncard] at ct
  have z : cycleRank X.1 = 0 := by
    rw [cycleRank,edgeCount_eq_ncard,vertexCount_eq_natCard]
    omega
  rw [z,zero_add]
  unfold mass charge distinguishedCount
  rw [Finset.sum_boole,Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext
  simp [edgeList,CoulombR3.Section2.mem_edgeFinset]

theorem decompose (F : Finset (Sym2 V)) (g : ℕ) (hg : 0 < g)
    (X : Graph) (acyc : X.1.sub.coe.IsAcyclic) :
    ∃ (Y : Graph) (L : List Graph),
      Decomp X (Y::L) ∧ stampedRank F Y.1 < g ∧
        ∀ Z ∈ L, g ≤ stampedRank F Z.1 ∧ stampedRank F Z.1 ≤ 2*g := by
  obtain ⟨x⟩ := X.2.coe.nonempty
  obtain ⟨S,L,cv,rs,ms,ls⟩ := pieces F g hg x.val (edgeList X) (of_connected X x)
  have get (A : Finset (Sym2 V)) : ∃ J : Graph, J.1 ≤ X.1 ∧
      (A ∈ S::L → edgeList J = A) := by
    by_cases ha : A ∈ S::L
    · have r : ∃ v, Rooted v A := by
        rcases List.mem_cons.mp ha with rfl|h
        · exact ⟨_,rs⟩
        · exact (ls A h).1
      obtain ⟨J,s,e⟩ := restrict X (cv.sub A ha) r
      exact ⟨J,s,fun _ => e⟩
    · exact ⟨X,StampedSubgraph.le_refl,fun h => (ha h).elim⟩
  choose pick sub eq using get
  have spec (A : Finset (Sym2 V)) (h : A ∈ S::L) :
      stampedRank F (pick A).1 = mass F A := by
    rw [rank F _ (acyclic_sub29 (sub A).1 acyc),eq A h]
  refine ⟨pick S,L.map pick,⟨?_,?_⟩,?_,?_⟩
  · change ∀ Y ∈ List.map pick (S::L), Y.1 ≤ X.1
    intro Y hy
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp hy
    exact sub U
  · change Covers (edgeList X) ((List.map pick (S::L)).map edgeList)
    have h : ((List.map pick (S::L)).map edgeList) = S::L := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) eq).trans (List.map_id _)
    rwa [h]
  · rw [spec S (by simp)]
    exact ms
  · intro Z hz
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hz
    rw [spec U (List.mem_cons_of_mem _ hU)]
    exact (ls U hU).2

end
end CoulombR12.PieceDetails
