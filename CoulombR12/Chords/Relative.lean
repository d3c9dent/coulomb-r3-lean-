import CoulombR12.Chords.Rank

/-! Count only the excess rank of the upper level graph over the retained subgraph. -/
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

lemma span_rank (a : T.IsTree) (Y : List (Sym2 V))
    (eq : T ⊓ D = restoreBridges D Y) :
    graphNullity (T ⊔ D) = graphNullity D := by
  have ac : (D.deleteEdges {e | e ∈ Y}).IsAcyclic := by
    intro u p h
    have z := (survive _ _).trans (eq.symm.le.trans inf_le_left)
    exact a.isAcyclic (p.mapLe z) (h.mapLe z)
  have c := a.connected.mono (show T ≤ T ⊔ D from le_sup_left)
  have h := (remove_internal c (show D ≤ T ⊔ D from le_sup_right) Y ac).2.2.2
  have b : (T ⊔ D).deleteEdges (D.edgeSet \ (restoreBridges D Y).edgeSet) = T := by
    rw [←eq]
    ext u v
    simp only [deleteEdges_adj,sup_adj,Set.mem_sdiff,mem_edgeSet,inf_adj]
    tauto
  rw [b,show graphNullity T = 0 by
    rw [graphNullity,a.isAcyclic.ncard_edgeSet_add_card_connectedComponent,Nat.sub_self],zero_add] at h
  exact h.symm

lemma relative_count (s : D ≤ G) (h : High G D w M) (l : M < x) :
    graphNullity (above G w x) = graphNullity (above D w x) +
      ((above G w x).edgeSet \ D.edgeSet).ncard := by
  have sub : above D w x ≤ above G w x :=
    fun _ _ b => ⟨s b.1,b.2⟩
  have re := reachable_eq_of_le_of_adj_reachable sub (by
    intro u v b
    by_cases c : D.Adj u v
    · exact (show (above D w x).Adj u v from ⟨c,b.2⟩).reachable
    exact h l b.1 b.2 c)
  have cc := card_connectedComponent_eq_of_reachable_iff
    (K₁ := above D w x) (K₂ := above G w x) (fun _ _ => by rw [re])
  have eq : (above G w x).edgeSet \ D.edgeSet =
      (above G w x).edgeSet \ (above D w x).edgeSet := by
    ext e; simp only [Set.mem_sdiff,mem_above]; tauto
  have z := graph_count (above D w x)
  have a := Set.ncard_le_ncard (edgeSet_mono sub) (Set.toFinite _)
  unfold graphNullity
  rw [eq,Set.ncard_sdiff (edgeSet_mono sub) (Set.toFinite _),← cc]
  omega

variable [DecidableEq V]

lemma relative_card {D : SimpleGraph H.verts} (s : D ≤ H.coe) 
    (h : High H.coe D (w ∘ embedEdge H) M) (l : M < x) :
    cycleRankAbove w H x = graphNullity (above D (w ∘ embedEdge H) x) +
      ((edges H \ retained H D).filter fun e => x < w e).card := by
  change graphNullity (above H.coe (w ∘ embedEdge H) x) = _
  rw [relative_count s h l, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  let U := (Set.toFinite ((above H.coe (w ∘ embedEdge H) x).edgeSet \ D.edgeSet)).toFinset
  congr 1
  change U.card = _
  rw [← Finset.card_image_of_injective U (embed_inj H)]
  congr 1
  ext e
  simp only [U,Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_sdiff,mem_above,comp_apply,
    Finset.mem_filter,Finset.mem_sdiff,retained,edges,SimpleGraph.mem_edgeFinset]
  rw [← H.image_coe_edgeSet_coe]
  constructor
  · rintro ⟨f,⟨⟨m,b⟩,c⟩,rfl⟩
    exact ⟨⟨⟨f,m,rfl⟩,fun ⟨g,d,t⟩ => c ((embed_inj H t) ▸ d)⟩,b⟩
  · rintro ⟨⟨⟨f,m,rfl⟩,c⟩,b⟩
    exact ⟨f,⟨⟨m,b⟩,fun d => c ⟨f,d,rfl⟩⟩,rfl⟩

end
end CoulombR12.Chords
