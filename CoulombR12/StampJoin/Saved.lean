import CoulombR3.Section2.Terminal

/-! Extra surviving edges for a part of the stamped graph after two prunings. -/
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

def core (H : StampedSubgraph G (Fin m)) : Finset (Sym2 V) :=
  (Set.toFinite (doublePrune H.sub).edgeSet).toFinset

def saved (H P : StampedSubgraph G (Fin m)) : Finset (Sym2 V) :=
  (Set.toFinite (((doublePrune H.sub).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
    (doublePrune P.sub).edgeSet)).toFinset

/-- Expose the two-round count, using the saved-edge argument from
CoulombR3.Section2.lemma_2_8_join. No conditions on the stamps are needed. -/
theorem saved_card (hPH : P ≤ H)
    (hPQ_union : edgeFinset H = edgeFinset P ∪ edgeFinset Q)
    (hPQ_shared : (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d) :
    (saved H P).card ≤ 4*d := by
  let S : Finset V := (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset
  -- Bound extra surviving edges of `P` in `doublePrune H` after 2 rounds: ≤ 4 * |S| ≤ 4 * d
  have h_sub_aux : ∀ (K₁ K : G.Subgraph), K₁ ≤ K → K ≤ H.sub →
      ∀ e ∈ (Set.toFinite (K.edgeSet \ K₁.edgeSet)).toFinset,
        e ∉ edgeFinset P → ∀ v ∈ e, v ∈ S ∨ v ∉ P.sub.verts := by
    intro K₁ K _ hKH e he heP v hv
    rw [Set.Finite.mem_toFinset] at he
    have heH : e ∈ edgeFinset H := mem_edgeFinset.mpr (SimpleGraph.Subgraph.edgeSet_mono hKH he.1)
    rw [hPQ_union, Finset.mem_union] at heH
    have heQ : e ∈ Q.sub.edgeSet := mem_edgeFinset.mp (heH.resolve_left heP)
    have hvQ : v ∈ Q.sub.verts := by
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
      rw [hw] at heQ
      exact Q.sub.edge_vert heQ
    by_cases hvP : v ∈ P.sub.verts
    · exact Or.inl ((Set.Finite.mem_toFinset _).mpr ⟨hvP, hvQ⟩)
    · exact Or.inr hvP
  -- Direct 2-round bound on extra surviving edges of `P`:
  have hstep : ∀ (K₁ K : G.Subgraph), K₁ ≤ K → K ≤ H.sub → K₁ ≤ P.sub →
      ((Set.toFinite (((pruneOnce K).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
        (pruneOnce K₁).edgeSet)).toFinset).card ≤
        3 * ((Set.toFinite ((K.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \ K₁.edgeSet)).toFinset).card +
          S.card := by
    intro K₁ K hKK hKH hK1P
    let A_old := (Set.toFinite ((K.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \ K₁.edgeSet)).toFinset
    let A_new := (Set.toFinite (((pruneOnce K).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
      (pruneOnce K₁).edgeSet)).toFinset
    let saved := A_new \ A_old
    have hsplit : A_new.card ≤ A_old.card + saved.card := by
      have hsub' : A_new ⊆ A_old ∪ saved := by
        intro e he
        by_cases h : e ∈ A_old
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
      exact (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    let endpoints : Finset V := A_old.biUnion (fun e => e.toFinset)
    have hend_card : endpoints.card ≤ 2 * A_old.card := by
      calc
        endpoints.card ≤ ∑ e ∈ A_old, e.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ A_old, 2 := Finset.sum_le_sum fun e _ => sym2_card_toFinset_le e
        _ = 2 * A_old.card := by simp [mul_comm]
    let B : Finset V := S ∪ endpoints
    have hB_card : B.card ≤ S.card + 2 * A_old.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hend_card _)
    have hsaved_witness : ∀ e ∈ saved, ∃ v ∈ B, v ∈ e ∧ subDeg K₁ v = 1 ∧ e ∈ K₁.edgeSet := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have he_new := (Set.Finite.mem_toFinset _).mp he.1
      have heK : e ∈ K.edgeSet := SimpleGraph.Subgraph.edgeSet_mono (pruneOnce_le K) he_new.1.1
      have heP : e ∈ (edgeFinset P : Set (Sym2 V)) := he_new.1.2
      have heK1 : e ∈ K₁.edgeSet := by
        by_contra hnot
        exact he.2 ((Set.Finite.mem_toFinset _).mpr ⟨⟨heK, heP⟩, hnot⟩)
      induction e using Sym2.ind with
      | _ u w =>
        have huw : K₁.Adj u w := heK1
        have hdeg_pos_u : 1 ≤ subDeg K₁ u := Finset.card_pos.mpr ⟨w, by simp [huw]⟩
        have hdeg_pos_w : 1 ≤ subDeg K₁ w := Finset.card_pos.mpr ⟨u, by simp [huw.symm]⟩
        have hnot_both : ¬(2 ≤ subDeg K₁ u ∧ 2 ≤ subDeg K₁ w) := by
          intro ⟨hu2, hw2⟩
          exact he_new.2 ⟨⟨K₁.edge_vert huw, hu2⟩, ⟨K₁.edge_vert huw.symm, hw2⟩, huw⟩
        have hprK : (pruneOnce K).Adj u w := he_new.1.1
        have hmemB : ∀ v, v ∈ P.sub.verts → subDeg K₁ v = 1 → 2 ≤ subDeg K v → v ∈ B := by
          intro v hvP hv1 hv2
          have hex : ∃ z, K.Adj v z ∧ ¬ K₁.Adj v z := by
            by_contra hall
            push Not at hall
            have hsubN : subNhd K v ⊆ subNhd K₁ v := by
              intro z hz
              simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact hall z hz
            have hcard := Finset.card_le_card hsubN
            rw [card_subNhd, card_subNhd] at hcard
            omega
          obtain ⟨z, hKz, hK1z⟩ := hex
          by_cases hPz : s(v, z) ∈ edgeFinset P
          · apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨s(v, z), ?_, by simp⟩
            rw [Set.Finite.mem_toFinset]
            exact ⟨⟨hKz, hPz⟩, hK1z⟩
          · have hez : s(v, z) ∈ (Set.toFinite (K.edgeSet \ K₁.edgeSet)).toFinset := by
              rw [Set.Finite.mem_toFinset]; exact ⟨hKz, hK1z⟩
            rcases h_sub_aux K₁ K hKK hKH s(v, z) hez hPz v (by simp) with hvS | hvnP
            · exact Finset.mem_union_left _ hvS
            · exact absurd hvP hvnP
        have huP : u ∈ P.sub.verts := hK1P.1 (K₁.edge_vert huw)
        have hwP : w ∈ P.sub.verts := hK1P.1 (K₁.edge_vert huw.symm)
        by_cases hu2 : 2 ≤ subDeg K₁ u
        · have hw1 : subDeg K₁ w = 1 := by omega
          exact ⟨w, hmemB w hwP hw1 hprK.2.1.2, by simp, hw1, heK1⟩
        · have hu1 : subDeg K₁ u = 1 := by omega
          exact ⟨u, hmemB u huP hu1 hprK.1.2, by simp, hu1, heK1⟩
    have hsaved_le : saved.card ≤ B.card := by
      by_cases hne : saved.Nonempty
      · obtain ⟨e0, he0⟩ := hne
        let v0 := (hsaved_witness e0 he0).choose
        let f : Sym2 V → V := fun e =>
          if h : e ∈ saved then (hsaved_witness e h).choose else v0
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro e he
          have he' : e ∈ saved := he
          show f e ∈ B
          simp only [f, he', ↓reduceDIte]
          exact (hsaved_witness e he').choose_spec.1
        · intro e₁ he₁ e₂ he₂ heq
          have he₁' : e₁ ∈ saved := he₁
          have he₂' : e₂ ∈ saved := he₂
          simp only [f, he₁', he₂', ↓reduceDIte] at heq
          have hv1 := (hsaved_witness e₁ he₁').choose_spec
          have hv2 := (hsaved_witness e₂ he₂').choose_spec
          set v := (hsaved_witness e₁ he₁').choose
          rw [← heq] at hv2
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv1.2.1
          obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv2.2.1
          have hadj1 : K₁.Adj v w₁ := by have := hv1.2.2.2; rw [hw₁] at this; exact this
          have hadj2 : K₁.Adj v w₂ := by have := hv2.2.2.2; rw [hw₂] at this; exact this
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1.2.2.1
          have h1 : w₁ ∈ ({w} : Finset V) := by
            rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1⟩
          have h2 : w₂ ∈ ({w} : Finset V) := by
            rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj2⟩
          simp only [Finset.mem_singleton] at h1 h2
          rw [hw₁, hw₂, h1.trans h2.symm]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    change A_new.card ≤ 3 * A_old.card + S.card
    omega
  -- Round 0: 0 extra edges
  have hround0 : ((Set.toFinite ((H.sub.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
      P.sub.edgeSet)).toFinset).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    exact he.2 (mem_edgeFinset.mp he.1.2)
  have hround1 := hstep P.sub H.sub hPH.1 le_rfl le_rfl
  rw [hround0] at hround1
  have hround2 := hstep (pruneOnce P.sub) (pruneOnce H.sub)
    (pruneOnce_mono hPH.1) (pruneOnce_le H.sub) (pruneOnce_le P.sub)
  let E_extra : Finset (Sym2 V) :=
    (Set.toFinite (((doublePrune H.sub).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
      (doublePrune P.sub).edgeSet)).toFinset
  have hS_card : S.card ≤ d := hPQ_shared
  have hE_extra_card : E_extra.card ≤ 4 * d := by
    have hr2 : E_extra.card ≤ 3 * ((Set.toFinite (((pruneOnce H.sub).edgeSet ∩
        (edgeFinset P : Set (Sym2 V))) \ (pruneOnce P.sub).edgeSet)).toFinset).card + S.card :=
      hround2
    omega
  exact hE_extra_card

end
end CoulombR12.StampJoin
