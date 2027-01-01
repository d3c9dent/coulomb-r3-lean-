import CoulombR12.PieceDetails.Reach

/-! Separate the two rooted remainders after removing one edge at the root. -/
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

def side (B : Finset (Sym2 V)) (r : V) :=
  B.filter (fun e => ∀ u ∈ e, Reach B r u)

lemma side_mem : s(x,y) ∈ side B r ↔ s(x,y) ∈ B ∧ Reach B r x := by
  rw [side,Finset.mem_filter]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,h _ (by simp)⟩
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro u hu
    rw [Sym2.mem_iff] at hu
    rcases hu with rfl|rfl
    · exact h
    · exact step h he

lemma rooted_side (B : Finset (Sym2 V)) (r : V) : Rooted r (side B r) := by
  intro u v e P hr cl
  have z := (side_mem.mp e).2 (fun w => Reach B r w ∧ P w) ⟨start,hr⟩ (by
    rintro i j hij ⟨hi,h⟩
    exact ⟨step hi hij,cl i j (side_mem.mpr ⟨hij,hi⟩) h⟩)
  exact z.2

lemma rooted_other (a : Rooted r (insert s(r,x) B)) : Rooted x (B \ side B r) := by
  intro u v e P hx cl
  obtain ⟨eu,nu⟩ := Finset.mem_sdiff.mp e
  have z := a u v (Finset.mem_insert_of_mem eu) (fun w => Reach B r w ∨ P w)
    (Or.inl start) (by
      intro i j hij hi
      rcases Finset.mem_insert.mp hij with h|h
      · rcases Sym2.eq_iff.mp h with ⟨_,e⟩|⟨_,e⟩
        · exact Or.inr (e.symm ▸ hx)
        · exact Or.inl (e.symm ▸ start)
      · by_cases l : Reach B r i
        · exact Or.inl (step l h)
        · exact Or.inr (cl i j (Finset.mem_sdiff.mpr
            ⟨h,fun y => l (side_mem.mp y).2⟩) (hi.resolve_left l)))
  exact z.resolve_left (fun h => nu (side_mem.mpr ⟨eu,h⟩))

lemma split (a : Rooted r A) (hne : A.Nonempty) :
    ∃ (x : V) (C D : Finset (Sym2 V)),
      Rooted r C ∧ Rooted x D ∧ Disjoint C D ∧ s(r,x) ∉ C ∪ D ∧
      A = insert s(r,x) (C ∪ D) ∧ C.card < A.card ∧ D.card < A.card := by
  obtain ⟨x,hx⟩ := incident a hne
  let B := A.erase s(r,x)
  have sub : side B r ⊆ B := Finset.filter_subset _ _
  have sm : B.card < A.card := Finset.card_erase_lt_of_mem hx
  have eq : insert s(r,x) B = A := Finset.insert_erase hx
  refine ⟨x,side B r,B \ side B r,rooted_side _ _,rooted_other (eq.symm ▸ a),
    Finset.disjoint_left.mpr (fun _ he hf => (Finset.mem_sdiff.mp hf).2 he),?_,?_,lt_of_le_of_lt (Finset.card_le_card sub) sm,
    lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) sm⟩
  · rw [Finset.union_sdiff_of_subset sub]
    exact Finset.notMem_erase _ _
  · rw [Finset.union_sdiff_of_subset sub,eq]

end
end CoulombR12.PieceDetails
