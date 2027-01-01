import CoulombR12.PieceDetails.Tree

/-! The remainder and ordered stamped pieces determine the original graph, including singletons. -/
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

variable {X Y Z : ConnStampedSubgraph G (Fin m)} {L : List (ConnStampedSubgraph G (Fin m))}

lemma covered (hx : Decomp X L) {e : Sym2 V} (he : e ∈ X.1.sub.edgeSet) :
    ∃ J ∈ L, e ∈ J.1.sub.edgeSet := by
  by_contra! h
  let f : Sym2 V → ℕ := fun u => if u = e then 1 else 0
  have z := hx.2.count f
  have zero : ((L.map edgeList).map fun U => ∑ u ∈ U, f u).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hn
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hA
    simp [f,edgeList,CoulombR3.Section2.mem_edgeFinset,h J hJ]
  rw [zero] at z
  simp [f,edgeList,CoulombR3.Section2.mem_edgeFinset,he] at z

lemma reconstruction (hx : Decomp X (Z::L)) (hy : Decomp Y (Z::L)) : X.1 ≤ Y.1 := by
  have edges : X.1.sub.edgeSet ⊆ Y.1.sub.edgeSet := by
    intro e he
    obtain ⟨J,hJ,hm⟩ := covered hx he
    exact Subgraph.edgeSet_mono (hy.1 J hJ).1 hm
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases Set.eq_empty_or_nonempty X.1.sub.edgeSet with h|h
    · obtain ⟨u,hu⟩ := Z.2.nonempty
      have ux := (hx.1 Z (by simp)).1.1 hu
      rw [verts_eq_singleton_of_connected_of_edgeSet_eq_empty X.1 X.2 h ux]
      exact Set.singleton_subset_iff.mpr ((hy.1 Z (by simp)).1.1 hu)
    · rw [verts_eq_support_of_connected_of_edgeSet_nonempty X.1 X.2 h]
      rintro v ⟨w,hvw⟩
      exact Y.1.sub.edge_vert (edges (Subgraph.mem_edgeSet.mpr hvw))
  · intro u v huv
    exact edges (Subgraph.mem_edgeSet.mpr huv)
  · intro e he
    obtain ⟨J,hJ,hm⟩ := covered hx ((X.1.stamp_support e).mp he)
    have hj := (J.1.stamp_support e).mpr hm
    exact ((hy.1 J hJ).2 e hj).trans ((hx.1 J hJ).2 e hj).symm

theorem recover (hx : Decomp X (Z::L)) (hy : Decomp Y (Z::L)) : X = Y :=
  Subtype.ext (StampedSubgraph.antisymm (reconstruction hx hy) (reconstruction hy hx))

end
end CoulombR12.PieceDetails
