import CoulombR12.GrowDetails.Ledger

/-! The exact attachment ledger extends to a spanning tree. A completed non-leaf move costs at most k edges per unit of cycle rank. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GrowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {F E : Finset (Sym2 V)}
    {H J I T : G.Subgraph} {w : Sym2 V → ℝ} {N M η α b δ : ℝ} {K R g k r : ℕ}

def Holds (N η : ℝ) (w : Sym2 V → ℝ) (J : G.Subgraph) (E : Finset (Sym2 V)) :=
  ∃ T : G.Subgraph, T ≤ J ∧ T.verts = J.verts ∧ T.coe.IsTree ∧ E ⊆ edges T ∧
    ∀ e ∈ E, N^η ≤ w e

theorem Holds.mono (a : Holds N η w J E) (sub : J ≤ H) (ch : H.Connected) :
    Holds N η w H E := by
  obtain ⟨T,tj,_,tree,kept,hw⟩ := a
  obtain ⟨L,tl,lh,lv,lt⟩ := extend (inferInstance : Finite V) ch tree (tj.trans sub)
  exact ⟨L,lh,lv,lt,kept.trans (mono_edges tl),hw⟩

theorem empty (N η : ℝ) (w : Sym2 V → ℝ) (ci : I.Connected) : Holds N η w I ∅ := by
  obtain ⟨x,hx⟩ := ci.nonempty
  obtain ⟨T,_,ti,tv,tt⟩ := extend (inferInstance : Finite V) ci (singleton_tree x) (by simpa using hx)
  exact ⟨T,ti,tv,tt,by simp,by simp⟩

theorem kept (hk : 1 ≤ k) (ci : I.Connected) (si : I.edgeSet.ncard ≤ k+2)
    (a : Ledger N η α b w g k I J E) :
    J.Connected ∧ Holds N η w J E ∧ J.edgeSet.ncard ≤ k+2+d J*k+E.card := by
  induction a with
  | start => exact ⟨ci,empty _ _ _ ci,by omega⟩
  | @rise J E H _ m rank ih =>
    obtain ⟨sub,ch,sz⟩ := move_basic hk ih.1 m
    have inc := Nat.mul_le_mul_right k (show d J + 1 ≤ d H from rank)
    rw [Nat.add_mul,one_mul] at inc
    exact ⟨ch,ih.2.1.mono sub ch,by have := ih.2.2;omega⟩
  | @leaf J E u v _ hu hv h hw ih =>
    obtain ⟨cj,⟨T,tj,tv,tree,keep,large⟩,sz⟩ := ih
    have tu : u ∈ T.verts := tv.symm ▸ hu
    have tn : v ∉ T.verts := tv.symm ▸ hv
    have miss : s(u,v) ∉ J.edgeSet := fun he => hv (J.edge_vert (J.adj_symm he))
    have ne : s(u,v) ∉ E := fun he => miss ((Set.Finite.mem_toFinset _).mp (mono_edges tj (keep he)))
    have eq : d (J ⊔ G.subgraphOfAdj h) = d J := by
      unfold d
      rw [touch_edges29,Set.ncard_insert_of_notMem miss,touch_verts29 _ hu,Set.ncard_insert_of_notMem hv]
      omega
    refine ⟨touch_conn29 J cj hu h,
      ⟨T ⊔ G.subgraphOfAdj h,sup_le_sup_right tj _,?_,
        ⟨(touch_conn29 T (Subgraph.connected_iff'.mpr tree.connected) tu h).coe,leaf29 T tree tu tn h⟩,
        ?_,?_⟩,?_⟩
    · rw [touch_verts29 T tu,touch_verts29 J hu,tv]
    · rw [show edges (T ⊔ G.subgraphOfAdj h) = insert s(u,v) (edges T) by ext;simp [edges]]
      exact Finset.insert_subset_insert _ keep
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact hw.le
      exact large e he
    · rw [eq,touch_edges29,Set.ncard_insert_of_notMem miss,Finset.card_insert_of_notMem ne]
      omega

end
end CoulombR12.GrowDetails
