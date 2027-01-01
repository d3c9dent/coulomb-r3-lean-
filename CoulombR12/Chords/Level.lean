import CoulombR3.Section3.PlainIntersection

/-! The upper rank ignores isolated vertices, and has an integrable logarithmic density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks CoulombR3.Section3
open FirstEquality (High retained mapped_edges mapped_le mapped_cap)
variable {V : Type} [Fintype V] {G B T D : SimpleGraph V} {w : Sym2 V → ℝ}
    {x M N ζ : ℝ} {H : G.Subgraph} {J : H.coe.Subgraph}

lemma spanning (D : G.Subgraph) (w : Sym2 V → ℝ) (x : ℝ) :
    graphNullity (above D.spanningCoe w x) = cycleRankAbove w D x := by
  rw [←rank_above]
  apply le_antisymm
  · rw [rank_above,← kruskalForest_chords_above_ncard]
    have ac := embed_acyclic (kruskalForest w D) [] (by simpa using kruskalForest_isAcyclic w D)
    simp only [List.map_nil,List.not_mem_nil,Set.ofPred_false,deleteEdges_empty] at ac
    refine (rank_drop_bound _ _ ac).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro e he
    rw [Set.mem_sdiff,mem_above,Subgraph.edgeSet_spanningCoe,Subgraph.edgeSet_spanningCoe] at he
    exact ⟨(mem_edgeSet_subgraphAbove_iff ..).mpr he.1,he.2⟩
  · let H := kruskalForest w (⊤ : D.spanningCoe.Subgraph)
    let B := asSub D.spanningCoe_le H
    have hv : B.verts = univ := by
      change H.verts = univ
      exact kruskalFold_verts _ _
    have ac : B.coe.IsAcyclic := kruskalForest_isAcyclic _ _
    rw [← kruskalForest_chords_above_ncard w (⊤ : D.spanningCoe.Subgraph)]
    refine (cycleRankAbove_le_forest w (D:=B) (J:=D) (by rw [hv]; exact subset_univ _) ac x).trans
      (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro e he
    refine ⟨?_,he.2⟩
    rw [mem_edgeSet_subgraphAbove_iff,Subgraph.edgeSet_top,Subgraph.edgeSet_spanningCoe]
    exact (mem_edgeSet_subgraphAbove_iff ..).mp he.1

lemma integrable_rank (H : G.Subgraph) (w : Sym2 V → ℝ) (p : 0 < M) :
    IntegrableOn (fun x => (cycleRankAbove w H x : ℝ) / x) (Ioi M) := by
  let chords : Finset (Sym2 V) := (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset
  have hpoint : ∀ x : ℝ, (cycleRankAbove w H x : ℝ) / x =
      ∑ e ∈ chords, (if x < w e then (1 : ℝ) else 0) / x := by
    intro x
    rw [← Finset.sum_div]
    congr 1
    rw [← kruskalForest_chords_above_ncard w H x]
    have hcard : ((subgraphAbove w H x).edgeSet \ (kruskalForest w H).edgeSet).ncard =
        (chords.filter fun e => x < w e).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext e
      simp only [chords, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
        mem_edgeSet_subgraphAbove_iff]
      tauto
    rw [hcard, Finset.sum_boole]
  simp_rw [hpoint]
  exact integrableOn_finset_sum_Ioi chords _ M (fun _ _ => integrableOn_indicator_inv_Ioi p)

end
end CoulombR12.Chords
