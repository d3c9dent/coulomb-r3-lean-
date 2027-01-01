import CoulombR12.Fan.Union
import CoulombR12.Fan.Exceptional
import CoulombR12.Leaves.Disjoint

/-! The total edge weight is used for the tree exclusion. Matching of the initial forecast marks removes at most two further members of a disjoint family. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


def present (w : Fin n → Fin n → ℝ) (i j : Fin n) :=
  i ≠ j ∧ (n:ℝ)^(-α₀) ≤ w i j

def regular (w : Fin n → Fin n → ℝ) (i : Fin n) :=
  ∀ j ≠ i, w i j ≤ (n:ℝ)^β₀

def tag (F : FlowData a T) (ψ : ℝ) (y : Sample n) (i j : Fin n) :=
  Passages.Marks.mark (Initial.background F) n ψ (y i) (y j)

lemma tag_symm : tag F ψ y₀ i j ↔ tag F ψ y₀ j i := Initial.flip_mark ..

def incident (F : FlowData a T) (ψ : ℝ) (y : Sample n) (i : Fin n) (W : FanWalk n) :=
  ∃ a, W.IsInternal a ∧ i ≠ W.vert a ∧ tag F ψ y i (W.vert a)

def irregular (w : Fin n → Fin n → ℝ) (W : FanWalk n) :=
  ∃ a, W.IsInternal a ∧ ∃ j ≠ W.vert a, (n:ℝ)^β₀ < w (W.vert a) j

def usable (F : FlowData a T) (ψ : ℝ) (y : Sample n) (w : Fin n → Fin n → ℝ)
    (i j : Fin n) (W : FanWalk n) :=
  ¬irregular w W ∧ ¬incident F ψ y i W ∧ ¬incident F ψ y j W

structure Between (w : Fin n → Fin n → ℝ) (i j : Fin n) (W : FanWalk n) : Prop where
  first : W.vert 0 = i
  last : W.vert (Fin.last W.nEdge) = j
  proper : i = j → 3 ≤ W.nEdge
  weight : ∀ a : Fin W.nEdge, (n:ℝ)^(-α₀) ≤ w (W.vert a.castSucc) (W.vert a.succ)

lemma one_end (q : Initial.lone F ψ A y₀) (h : disjoint walk) (i : Fin n) :
    (Finset.univ.filter (fun l => incident F ψ y₀ i (walk l))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k a l b
  by_contra kl
  obtain ⟨v,m,j,t⟩ := (Finset.mem_filter.mp a).2
  obtain ⟨u,r,o,e⟩ := (Finset.mem_filter.mp b).2
  exact (q _ _ _ j o (h k l kl v m u r) t).1 e

lemma few_irregular (nt : 1 < (n:ℝ)) (tree : ExtendedTree w hw ((n:ℝ)^(2:ℝ)))
    (h : disjoint walk) (b : ∀ l, Between w i j (walk l)) :
    (Finset.univ.filter (fun l => irregular w (walk l))).card ≤ m₀-1 := by
  let I := Finset.univ.filter (fun l => irregular w (walk l))
  by_cases g : 0 < I.card
  · let f := I.equivFin.symm
    refine exceptional_le g w hw nt (fun l => walk (f l).val) ?_ ?_ ?_
      (fun l => (b _).weight) (fun l => (Finset.mem_filter.mp (f l).property).2) tree
    · exact fun l => (b _).first.trans (b _).first.symm
    · exact fun l => (b _).last.trans (b _).last.symm
    · intro l r h₁
      exact h _ _ (fun e => h₁ (f.injective (Subtype.ext e)))
  · exact (Nat.eq_zero_of_not_pos g).le.trans (Nat.zero_le _)

theorem select (q : Initial.lone F ψ A y₀) (nt : 1 < (n:ℝ))
    (tree : ExtendedTree w hw ((n:ℝ)^(2:ℝ)))
    (h : disjoint walk) (b : ∀ l, Between w i j (walk l))
    (large : bound C < m) :
    ∃ f : Fin (copies C) ↪ Fin m, ∀ l, usable F ψ y₀ w i j (walk (f l)) := by
  let G := Finset.univ.filter fun l => usable F ψ y₀ w i j (walk l)
  let H := Finset.univ.filter fun l => irregular w (walk l)
  let L (a) := Finset.univ.filter fun l => incident F ψ y₀ a (walk l)
  have sub : Finset.univ ⊆ G ∪ H ∪ L i ∪ L j := by
    intro l _
    by_cases a : irregular w (walk l)
    · simp [H,a]
    by_cases a₁ : incident F ψ y₀ i (walk l)
    · simp [L,a₁]
    by_cases a₂ : incident F ψ y₀ j (walk l)
    · simp [L,a₂]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,a₁,a₂⟩)))
  have len : m ≤ G.card+H.card+(L i).card+(L j).card := by
    have co := Finset.card_le_card sub
    rw [Finset.card_univ,Fintype.card_fin] at co
    refine co.trans ((Finset.card_union_le _ _).trans ?_)
    apply Nat.add_le_add_right
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le G H) _)
  have o : H.card ≤ m₀-1 := few_irregular nt tree h b
  have o₁ : (L i).card ≤ 1 := one_end q h i
  have o₂ : (L j).card ≤ 1 := one_end q h j
  have le : copies C ≤ G.card := by unfold bound at large; omega
  let f := (Fin.castLEEmb le).trans G.equivFin.symm.toEmbedding
  exact ⟨f.trans (Function.Embedding.subtype _),fun l => (Finset.mem_filter.mp (f l).property).2⟩

end
end CoulombR12.Fan
