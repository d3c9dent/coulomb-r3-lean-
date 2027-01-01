import CoulombR12.Bands.Family

/-! Packing on the spanning subtree with exact length, disjointness and coverage of the selected paths. -/
open Set Function
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Bands
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {z x y : V} {b k l : ℕ}
set_option maxHeartbeats 850000

lemma band_limits (a : b ∈ packBands) : 2 ≤ b ∧ b ≤ 26 := by
  simp only [packBands,Finset.mem_insert,Finset.mem_singleton] at a
  omega

/-- Full annulus conclusion of l:pack, in particular excluding any extra
vertices or edges between the chosen chains. -/
theorem pack
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (P : SimpleGraph V) {n M0 : ℕ} (hn : 1 ≤ n)
    (hfan : FanPathBound P M0)
    (chords : Finset (Sym2 V))
    (hchords : ∀ e ∈ chords, IsPresentChord D hD P e)
    (hK : packK n M0 ≤ chords.card) :
    (∃ F : Finset (Sym2 V), F ⊆ chords ∧ F.card = n ∧
      (∀ e ∈ F, chordCycleLen D e ≤ 300) ∧
      (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
        Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)) ∨
    (∃ (I : Finset V) (w : V → V),
      2 * n ≤ I.card ∧
      (∀ z ∈ I, s(z, w z) ∈ chords) ∧
      ((I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂) ∧
      (∀ z ∈ I, 32 < D.dist z root) ∧
      (∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z') ∧
      (let S := insert root (I ∪ I.image w)
       let U := spanTree D hD root S
       letI := Classical.decRel U.Adj
       ∃ I' ⊆ I, n ≤ I'.card ∧ ∀ z ∈ I',
         ∃ hz : z ∈ spanVerts D hD root S,
         ∃ b ∈ packBands,
           1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
           (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
           (2 ≤ b ∧ b ≤ 26) ∧ Strips U ⟨z,hz⟩ b)) := by
  classical
  rcases lemma_2_5_pack D hD root P hn hfan chords hchords hK with
    h|⟨I,w,c,d,e,f,g,h⟩
  · exact Or.inl h
  refine Or.inr ⟨I,w,c,d,e,f,g,?_⟩
  let S := insert root (I ∪ I.image w)
  let U := spanTree D hD root S
  have t : U.IsTree := spanTree_isTree D hD root S (Finset.mem_insert_self ..)
  dsimp only at h ⊢
  obtain ⟨I',s,l,v⟩ := h
  refine ⟨I',s,l,?_⟩
  intro z a
  obtain ⟨hz,b,hb,p,q,r,_⟩ := v z a
  have i := band_limits hb
  refine ⟨hz,b,hb,p,q,i,?_⟩
  exact Band.strips ⟨t,by omega,r⟩

end
end CoulombR12.Bands
