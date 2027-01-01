import CoulombR12.Lag.Lift
import CoulombR12.Lag.Bridge

/-! R12 lag estimate. An edge whose multiplier does not exhaust its entire excess weight has a controlled median and width. Only cyclic edges need this information. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Sync Repetition
open Reduction.Blocks
variable {V : Type} [Fintype V] {D G : SimpleGraph V} {R k n : ℕ}
    {M A B b ε x : ℝ} {q : Sym2 V → ℝ → ℝ} {h τ s w : Sym2 V → ℝ} {a : Multiplier V}

def Caps (D : SimpleGraph V) (w h τ : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (M A B : ℝ) (a : Multiplier V) :=
  ∀ e ∈ cyclic (above D w M), ∀ t, a.val e t < w e/M →
    Central q h τ A B e ∧ 1 + |t-τ e|/h e ≤ a.val e t

def ρ (M : ℝ) (w h s : Sym2 V → ℝ) (a : Multiplier V) (e : Sym2 V) :=
  width M (w e) (h e) (a.val e (s e))

abbrev lost (M : ℝ) (w h s : Sym2 V → ℝ) (a : Multiplier V) (e : Sym2 V) (x : ℝ) :=
  let d := ρ M w h s a e
  (4*(d + |offset d (a.val e (s e))-0|))⁻¹ < x ∧ x ≤ (4*d)⁻¹

variable (hm : 0 < M) (hb : b ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h1 : A*ε ≤ 1/4) (h2 : (2*B*A+1)*ε < 1/2)
    (hq : ∀ e, Monotone (q e))
    (small : ∀ S, loopSet (above D w M) S → S.card ≤ k)
    (safe : ¬ Single D q w k b ε)

include hb hq small safe in
lemma span {S : Finset (Sym2 V)} (xp : 0 < x) (hx : M ≤ x) (loop : loopSet (above D w x) S)
    (ne : S.Nonempty) : cycleSpan q S ne ≤ ε/x := by
  have le : above D w x ≤ above D w M := fun _ _ a => ⟨a.1,hx.trans_lt a.2⟩
  obtain ⟨base,heavy⟩ := loop_above loop
  have low : x ≤ cycleMinWeight w S ne := Finset.le_inf' ne w fun e he => (heavy _ he).le
  rw [le_div_iff₀ xp]
  by_contra! hgt
  exact safe ⟨S,base,small S (loop_mono le loop),fun e he => hb.trans_lt (hx.trans_lt (heavy _ he)),
    ne,hgt.trans_le (mul_le_mul_of_nonneg_left low (cycleSpan_nonneg q hq _ ne))⟩

include hm hb ha hc h1 h2 hq small safe

theorem intact (caps : Caps D w h τ q M A B a) (hx : M < x) (S : Finset (Sym2 V))
    (loop : loopSet (above D w x) S)
    (dis : Disjoint S ((cyclic (above D w M)).filter (fun e => lost M w h s a e x))) :
    ∀ e ∈ S, ∀ f ∈ S, |s e-s f| < 1/x := by
  have xp := hm.trans hx
  have le : above D w x ≤ above D w M := fun _ _ a => ⟨a.1,hx.trans a.2⟩
  have l := loop_mono le loop
  have ne : S.Nonempty := Finset.card_pos.mp (by have := loop_card loop; omega)
  have mem (e) (he : e ∈ S) : e ∈ cyclic (above D w M) := cyclic_iff.mpr ⟨S,l,he⟩
  have bound := span hb hq small safe xp hx.le loop ne
  have info (e) (he : e ∈ S) : Central q h τ A B e ∧
      0 < h e ∧ h e + |s e-τ e| ≤ (4*x)⁻¹ := by
    apply survive hm hx ((loop_above loop).2 _ he) (a.one e (s e))
    · intro lt
      obtain ⟨u,v⟩ := caps e (mem e he) _ lt
      exact ⟨u,u.1,quarter xp ha bound h1 (u.2.1.trans
        (mul_le_mul_of_nonneg_left (span_controls hq ne he).1 ha)),v⟩
    · exact fun j => Finset.disjoint_left.mp dis he (Finset.mem_filter.mpr ⟨mem _ he,j⟩)
  refine strict_span xp ha hc bound h1 h2 S h τ s (fun e => q e (1/2))
    (fun e he => (info e he).2.1.le)
    (fun e he => (info e he).1.2.1.trans
      (mul_le_mul_of_nonneg_left (span_controls hq ne he).1 ha))
    (fun e he => (info e he).1.2.2) ?_ (fun e he _ => (info e he).2.2)
  intro e he f hf
  obtain ⟨u,v⟩ := (span_controls hq ne he).2
  obtain ⟨c,d⟩ := (span_controls hq ne hf).2
  rw [cycleSpan,abs_le]
  constructor <;> linarith

end
end CoulombR12.Lag
