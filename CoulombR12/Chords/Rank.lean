import CoulombR3.Section3.PlainIntersection

/-! Rank is unchanged at every threshold when all cycles are in a given subgraph. -/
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

lemma cyclic_in (h : ↑(cyclic G) ⊆ D.edgeSet) : cyclic G ⊆ cyclic D := by
  intro e a
  obtain ⟨S,⟨z,p,c,rfl⟩,s⟩ := cyclic_iff.mp a
  have t : ∀ f ∈ p.edges, f ∈ D.edgeSet :=
    fun f m => h (cyclic_iff.mpr ⟨_,⟨z,p,c,rfl⟩,List.mem_toFinset.mpr m⟩)
  exact cyclic_iff.mpr ⟨_,⟨z,p.transfer D t,c.transfer t,by rw [Walk.edges_transfer]⟩,s⟩

lemma rank_from_cycles (h : ↑(cyclic G) ⊆ D.edgeSet) : graphNullity G ≤ graphNullity D := by
  suffices ∀ k : ℕ, graphNullity G ≤ k → graphNullity G ≤ graphNullity D from this _ le_rfl
  intro k
  induction k generalizing G D with
  | zero => exact fun b => b.trans (Nat.zero_le _)
  | succ k ih =>
    intro a
    by_cases c : G.IsAcyclic
    · rw [graphNullity,c.ncard_edgeSet_add_card_connectedComponent,Nat.sub_self]
      exact Nat.zero_le _
    unfold IsAcyclic at c
    push Not at c
    obtain ⟨z,p,cy⟩ := c
    have s : p.edges.toFinset.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by norm_num) (loop_card ⟨z,p,cy,rfl⟩))
    obtain ⟨e,he⟩ := s
    have v : e ∈ cyclic G := cyclic_iff.mpr ⟨_,⟨z,p,cy,rfl⟩,he⟩
    have i := drop_rank v
    have j := drop_rank (cyclic_in h v)
    have m : ↑(cyclic (G.deleteEdges {e})) ⊆ (D.deleteEdges {e}).edgeSet := by
      intro f hf
      obtain ⟨S,l,b⟩ := cyclic_iff.mp hf
      rw [edgeSet_deleteEdges]
      have t := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hf).1
      rw [edgeSet_deleteEdges] at t
      exact ⟨h (cyclic_iff.mpr ⟨S,loop_mono (deleteEdges_le _) l,b⟩),t.2⟩
    have := ih m (by omega)
    omega

theorem above_rank (s : D ≤ B) (e : graphNullity B = graphNullity D)
    (w : Sym2 V → ℝ) (x : ℝ) :
    graphNullity (above B w x) = graphNullity (above D w x) := by
  refine le_antisymm (rank_from_cycles ?_) (rank_mono (fun _ _ h => ⟨s h.1,h.2⟩))
  intro f l
  obtain ⟨S,h,m⟩ := cyclic_iff.mp l
  have t := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp l).1
  refine mem_above.mpr ⟨?_,(mem_above.mp t).2⟩
  by_contra ne
  have u : D ≤ B.deleteEdges {f} :=
    fun _ _ a => deleteEdges_adj.mpr ⟨s a,fun b => ne ((mem_singleton_iff.mp b) ▸ a)⟩
  have i := rank_mono u
  have j := drop_rank (D:=B) (cyclic_iff.mpr ⟨S,loop_mono (K:=above B w x) (fun _ _ a => a.1) h,m⟩)
  omega

end
end CoulombR12.Chords
