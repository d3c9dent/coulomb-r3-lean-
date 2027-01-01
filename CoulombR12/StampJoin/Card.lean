import CoulombR12.StampJoin.Saved

/-! Total number of incidences after pruning and the cost of saved edges. -/
open Set
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampJoin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m d : ℕ}
variable {H P Q : StampedSubgraph G (Fin m)}

/-- Each of the at most eight d saved edges contributes two incidences. -/
theorem core_card (p : P ≤ H) (q : Q ≤ H)
    (u : edgeFinset H = edgeFinset P ∪ edgeFinset Q)
    (s : (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d) :
    (core H).card ≤ (core P).card + (core Q).card + 8*d := by
  have a := saved_card p u s
  have b := saved_card q (u.trans (Finset.union_comm ..))
    (show (Set.toFinite (Q.sub.verts ∩ P.sub.verts)).toFinset.card ≤ d by
      apply le_trans _ s
      apply Finset.card_le_card
      intro v hv
      have k := (Set.Finite.mem_toFinset _).mp hv
      exact (Set.Finite.mem_toFinset _).mpr ⟨k.2,k.1⟩)
  have f : core H ⊆ (core P ∪ core Q) ∪ (saved H P ∪ saved H Q) := by
    intro e h
    have l := (Set.Finite.mem_toFinset _).mp h
    have r : e ∈ edgeFinset H := mem_edgeFinset.mpr
      (SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le H.sub) l)
    rw [u,Finset.mem_union] at r
    simp only [Finset.mem_union,core,saved,Set.Finite.mem_toFinset,Set.mem_sdiff,
      Set.mem_inter_iff,Finset.mem_coe]
    rcases r with k|k
    · by_cases j : e ∈ (doublePrune P.sub).edgeSet
      · exact Or.inl (.inl j)
      · exact Or.inr (.inl ⟨⟨l,k⟩,j⟩)
    · by_cases j : e ∈ (doublePrune Q.sub).edgeSet
      · exact Or.inl (.inr j)
      · exact Or.inr (.inr ⟨⟨l,k⟩,j⟩)
  have c := (Finset.card_le_card f).trans (Finset.card_union_le ..)
  have e := Finset.card_union_le (core P) (core Q)
  have g := Finset.card_union_le (saved H P) (saved H Q)
  omega

theorem incidences (H : StampedSubgraph G (Fin m)) :
    (∑ v : V, ((subNhd (doublePrune H.sub) v).card : ℝ)) = 2 * (core H).card := by
  have two : ∀ e : Sym2 V, (Sym2.lift ⟨fun _ _ => (1:ℝ) + 1,
      fun _ _ => add_comm _ _⟩ e) = 2 := by
    intro e
    induction e using Sym2.ind with
    | _ a b => norm_num
  have h := sum_subNhd_eq_sum_edgeFinset (doublePrune H.sub) (fun _ _ => (1:ℝ))
  simpa only [core,Finset.sum_const,nsmul_eq_mul,two,mul_one,one_mul,mul_comm] using h

end
end CoulombR12.StampJoin
