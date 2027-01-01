import CoulombR12.Tree.Packed

/-! Pick the ordered subfamily before introducing any root phase, pin measure, or history. The two classes can later use different comparison coordinates. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Short
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {tree : G.IsTree}
    [DecidableRel G.Adj] {root : V} {r : ℕ} {Q : Finset (Sym2 V)}
    {tag : Sym2 V → Bool} {flag : Bool} {L : List (Sym2 V)}

def Available (G : SimpleGraph V) (tree : G.IsTree) [DecidableRel G.Adj] (root : V)
    (Q : Finset (Sym2 V)) (r : ℕ) :=
  ∃ L : List (Sym2 V), L.Nodup ∧ L.length = 2*r ∧
    (∀ e ∈ L, e ∈ Q ∧ chordCycleLen G e ≤ 300) ∧
    L.Pairwise (Tree.before G tree root)

structure Selected (G : SimpleGraph V) (tree : G.IsTree) [DecidableRel G.Adj] (root : V)
    (Q : Finset (Sym2 V)) (r : ℕ) (tag : Sym2 V → Bool)
    (flag : Bool) (L : List (Sym2 V)) : Prop where
  nodup : L.Nodup
  length : L.length = r
  edge : ∀ e ∈ L, e ∈ Q ∧ chordCycleLen G e ≤ 300 ∧ tag e = flag
  order : L.Pairwise (Tree.before G tree root)

omit [Fintype V] [DecidableEq V] in
lemma majority (L : List (Sym2 V)) (c : L.length = 2*r) (tag : Sym2 V → Bool) :
    ∃ (flag : Bool) (K : List (Sym2 V)), K.Sublist L ∧ K.length = r ∧
      ∀ e ∈ K, tag e = flag := by
  have z (p : Sym2 V → Bool) (flag : Bool) (q : r ≤ (L.filter p).length)
      (u : ∀ e, p e = true → tag e = flag) :
      ∃ K : List (Sym2 V), K.Sublist L ∧ K.length = r ∧ ∀ e ∈ K, tag e = flag := by
    have t := List.take_sublist r (L.filter p)
    exact ⟨_,t.trans (List.filter_sublist ..),by rw [List.length_take,min_eq_left q],
      fun _ h => u _ (List.mem_filter.mp (t.subset h)).2⟩
  by_cases h : r ≤ (L.filter tag).length
  · exact ⟨true,z tag true h (fun _ p => p)⟩
  have e := L.length_eq_length_filter_add tag
  exact ⟨false,z (!tag ·) false (by omega) (by simp)⟩

theorem select (h : Available G tree root Q r) (tag : Sym2 V → Bool) :
    ∃ flag L, Selected G tree root Q r tag flag L := by
  obtain ⟨L,d,i,p,z⟩ := h
  obtain ⟨f,K,s,l,e⟩ := majority L i tag
  exact ⟨f,K,d.sublist s,l,fun j m => ⟨(p j (s.subset m)).1,(p j (s.subset m)).2,e j m⟩,
    z.sublist s⟩

end
end CoulombR12.Short
