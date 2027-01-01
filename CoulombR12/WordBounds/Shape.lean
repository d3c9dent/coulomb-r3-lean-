import CoulombR3.Section3.WordsShape

/-! Variation for walks with only the repeated nonregular edges constrained to be a matching. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {l m R M : ℕ}

def repeated (W : ForceWalk G l) (e : Sym2 V) :=
  2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card

/-- Lemma l:walkshape. The matching condition is imposed only on
nonregular edges which actually repeat. A nonregular edge visited once
is harmless in the contraction argument. -/
theorem lemma_walkshape (hm : 0 < m) (hl : 0 < l)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (sub : H.sub = W.support)
    (Reg : Set (Sym2 V))
    (matched : IsMatching (fun e f : Sym2 V => e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f)
      {e | e ∈ W.support.edgeSet ∧ e ∉ Reg ∧ repeated W e})
    (rank : graphNullity W.support.coe ≤ R)
    (count : ((Section2.edgeFinset H).filter fun e => e ∈ Reg ∧ repeated W e).card ≤ M)
    (size : (Section2.edgeFinset H).card ≤ 200*m)
    (kept : Sym2 V → Fin l) (ok : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e)
    (raw : Fin l → Fin m) (mono : Monotone raw ∨ Antitone raw)
    (shift : ∀ e ∈ W.support.edgeSet, ∀ s : Fin m, H.stamp e = some s →
        |((s : ℕ) : ℝ) - (raw (kept e) : ℕ)| ≤ 1) :
    stampVariation H ≤ 409 + 144 * (R : ℝ) + 8 * (M : ℝ) := by
  let A : Set (Sym2 V) := {e | e ∈ Reg ∨ ¬repeated W e}
  have h (e) (u : e ∈ W.support.edgeSet \ A) :
      e ∈ W.support.edgeSet ∧ e ∉ Reg ∧ repeated W e :=
    ⟨u.1,fun v => u.2 (.inl v),Classical.byContradiction fun v => u.2 (.inr v)⟩
  refine lemma_3_1_walkshape_bounded (R:=R) (M:=M) hm hl W H sub A
    (fun e x f y => matched e (h _ x) f (h _ y)) ?_ ?_ size kept ok raw mono shift
  · have c := (ForceWalk.support_connected hl W).coe
    unfold graphNullity at rank
    rw [card_connectedComponent_eq_one_iff.mpr c,coe_edgeSet_ncard,Nat.card_coe_set_eq] at rank
    rw [←edgeCount_eq_card_edgeFinset,edgeCount_eq_ncard,sub,
      ←Set.ncard_eq_toFinset_card]
    omega
  refine le_trans (Finset.card_le_card ?_) count
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  refine ⟨he.1,?_,he.2.2⟩
  exact (show e ∈ Reg ∨ ¬repeated W e from he.2.1).resolve_right (fun n => n he.2.2)

end
end CoulombR12.WordBounds
