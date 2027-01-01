import CoulombR12.GrowDetails.Forest

/-! Record new-vertex attachments along arbitrary legal growth histories. -/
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

/-- The ledger retains exactly the heavy attachments that introduce one vertex.
Every other move increases the cycle rank, including an internal heavy edge. -/
inductive Ledger (N η α b : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) (I : G.Subgraph) :
    G.Subgraph → Finset (Sym2 V) → Prop where
  | start : Ledger N η α b w g k I I ∅
  | leaf {J : G.Subgraph} {E : Finset (Sym2 V)} {u v : V} : Ledger N η α b w g k I J E →
      u ∈ J.verts → v ∉ J.verts → (h : G.Adj u v) → N^η < w s(u,v) →
      Ledger N η α b w g k I (J ⊔ G.subgraphOfAdj h) (insert s(u,v) E)
  | rise {J : G.Subgraph} {E : Finset (Sym2 V)} {H : G.Subgraph} : Ledger N η α b w g k I J E → Move N η α b w g k J H → d J < d H →
      Ledger N η α b w g k I H E

theorem Ledger.path (p : Ledger N η α b w g k I J E) :
    Relation.ReflTransGen (Move N η α b w g k) I J := by
  induction p with
  | start => exact .refl
  | @leaf J E u v _ hu hv h hw ih =>
    have ne : s(u,v) ∉ J.edgeSet := fun he => hv (J.edge_vert (J.adj_symm he))
    exact ih.tail (Or.inl ⟨u,hu,v,h,ne,hw,rfl⟩)
  | rise _ m _ ih => exact ih.tail m

lemma move_basic (hk : 1 ≤ k) (cj : J.Connected) (h : Move N η α b w g k J H) :
    J ≤ H ∧ H.Connected ∧ H.edgeSet.ncard ≤ J.edgeSet.ncard+k := by
  rcases h with ⟨u,hu,v,e,miss,_,rfl⟩|⟨sub,con,_,size,_⟩
  · refine ⟨le_sup_left,touch_conn29 J cj hu e,?_⟩
    rw [touch_edges29,Set.ncard_insert_of_notMem miss]
    omega
  · rw [Finset.card_sdiff_of_subset (mono_edges sub),card_edges,card_edges] at size
    exact ⟨sub,con,by omega⟩

lemma track (hk : 1 ≤ k) (ci : I.Connected)
    (p : Relation.ReflTransGen (Move N η α b w g k) I J) :
    J.Connected ∧ ∃ E, Ledger N η α b w g k I J E := by
  induction p with
  | refl => exact ⟨ci,∅,.start⟩
  | @tail J H _ m ih =>
    obtain ⟨cj,E,a⟩ := ih
    refine ⟨(move_basic hk cj m).2.1,?_⟩
    by_cases rise : d J < d H
    · exact ⟨E,.rise a m rise⟩
    rcases m with ⟨u,hu,v,h,miss,hw,rfl⟩|⟨_,_,r,_⟩
    · by_cases hv : v ∈ J.verts
      · have vv := cj.coe.card_vert_le_card_edgeSet_add_one
        rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at vv
        unfold d at rise
        rw [touch_edges29,Set.ncard_insert_of_notMem miss,touch_verts29 _ hu,
          Set.insert_eq_of_mem hv] at rise
        omega
      exact ⟨_,.leaf a hu hv h hw⟩
    exact (rise r).elim

end
end CoulombR12.GrowDetails
