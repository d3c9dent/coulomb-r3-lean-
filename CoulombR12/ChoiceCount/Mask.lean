import CoulombR3.Section3.SeedEncode
import CoulombR3.Section3.PlainEncode

/-! Encoding the synchronization groups by a bounded deletion list (eq:countchoices). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

variable {V : Type} [DecidableEq V]

/-- The synchronized group in a move is a subset of the deletions.
Record its membership only at those positions, never on the entire host. -/
abbrev Action (V : Type) (m : ℕ) :=
  Sym2 V ⊕ ((Sym2 V × Option (Sym2 V)) ⊕ Set (Fin m))

def flags (L : List (Sym2 V)) (m : ℕ) (s : Finset (Sym2 V)) : Set (Fin m) :=
  {i | ∃ x ∈ s, L[i.val]? = some x}

def action (L : List (Sym2 V)) (m : ℕ) : Move V → Action V m
  | .weak e => .inl e
  | .ordinary e d => .inr (.inl (e,d))
  | .group s => .inr (.inr (flags L m s))

lemma mask_sub {L : List (Sym2 V)} {s t : Finset (Sym2 V)}
    (size : L.length ≤ m) (a : s ⊆ L.toFinset)
    (eq : flags L m s ⊆ flags L m t) : s ⊆ t := by
  intro e h
  obtain ⟨i,hi,w⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (a h))
  have z : L[i]? = some e := by rw [List.getElem?_eq_getElem hi,w]
  obtain ⟨x,hx,v⟩ := @eq ⟨i,hi.trans_le size⟩ ⟨e,h,z⟩
  have := Option.some.inj (v.symm.trans z)
  exact this ▸ hx

lemma contains {t : Move V} {l : List (Move V)} (h : t ∈ l) : t.edges ⊆ covered l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|b
    · exact Finset.subset_union_left
    exact (ih b).trans Finset.subset_union_right

lemma read {L : List (Sym2 V)} {s t : List (Move V)}
    (size : L.length ≤ m) (a : covered s ⊆ L.toFinset) (b : covered t ⊆ L.toFinset)
    (hs : s.length ≤ J) (ht : t.length ≤ J)
    (eq : serial s J (action L m) = serial t J (action L m)) : s = t := by
  refine serial_inj hs ht ?_ eq
  intro x hx y hy h
  cases x <;> cases y <;> simp only [action,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,Move.weak.injEq,Move.ordinary.injEq,Move.group.injEq] at h ⊢
  · exact h
  · exact h
  · exact Finset.Subset.antisymm
      (mask_sub size (fun _ e => a (contains hx e)) h.le)
      (mask_sub size (fun _ e => b (contains hy e)) h.ge)

end
end CoulombR12.ChoiceCount
