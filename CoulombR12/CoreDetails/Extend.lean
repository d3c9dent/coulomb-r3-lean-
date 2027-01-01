import CoulombR12.CoreDetails.Scale

/-! Tree extension to an exact prescribed size from any connected retained subgraph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X Y : Finset (Sym2 V)}
    {A J T : G.Subgraph} {w : Sym2 V → ℝ} {N α a b δ : ℝ} {g k m r : ℕ}
attribute [local irreducible] Sync.size

/-- Grow the spanning tree of the retained root by exactly the desired number
of vertices, keeping every new edge outside the root. -/
theorem extend_exact (cj : J.Connected) (sub : A ≤ J)
    (tree : T.coe.IsTree) (ta : T ≤ A) (tv : T.verts = A.verts)
    (size : A.verts.ncard+m ≤ J.verts.ncard) :
    ∃ U : G.Subgraph, T ≤ U ∧ U ≤ J ∧ U.coe.IsTree ∧
      (edges U \ edges T).card = m ∧ edges U \ edges T ⊆ edges J \ edges A := by
  induction m with
  | zero => exact ⟨T,le_rfl,ta.trans sub,tree,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨U,tu,uj,tr,num,keep⟩ := ih (by omega)
    have cu := Subgraph.connected_iff'.mpr tr.connected
    have ne : U.verts ≠ J.verts := by
      intro eq
      have hu := (isTree_iff_connected_and_card.mp tr).2
      have ht := (isTree_iff_connected_and_card.mp tree).2
      rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq,eq] at hu
      rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq,tv] at ht
      rw [Finset.card_sdiff_of_subset (mono_edges tu),card_edges,card_edges] at num
      omega
    obtain ⟨u,hu,v,hv,h⟩ := boundary cj cu uj ne
    let B := U ⊔ G.subgraphOfAdj (J.adj_sub h)
    have miss : s(u,v) ∉ edges U := fun he =>
      hv (U.edge_vert (U.adj_symm ((Set.Finite.mem_toFinset _).mp he)))
    have ma : s(u,v) ∉ edges A := fun he =>
      hv (tu.1 (tv.symm ▸ A.edge_vert (A.adj_symm ((Set.Finite.mem_toFinset _).mp he))))
    have z : edges B = insert s(u,v) (edges U) := by ext;simp [B,edges]
    have z' : edges B \ edges T = insert s(u,v) (edges U \ edges T) := by
      rw [z,Finset.insert_sdiff_of_notMem _ (show s(u,v) ∉ edges T from fun hx => miss (mono_edges tu hx))]
    refine ⟨B,tu.trans le_sup_left,sup_le uj (subgraphOfAdj_le_of_adj J h),
      ⟨(touch_conn29 U cu hu _).coe,leaf29 U tr hu hv _⟩,?_,?_⟩
    · rw [z',Finset.card_insert_of_notMem (fun he => miss (Finset.mem_sdiff.mp he).1),num]
    · rw [z']
      exact Finset.insert_subset (Finset.mem_sdiff.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Subgraph.mem_edgeSet.mpr h),ma⟩) keep

end
end CoulombR12.CoreDetails
