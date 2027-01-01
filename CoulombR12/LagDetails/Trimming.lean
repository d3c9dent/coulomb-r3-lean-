import CoulombR12.LagDetails.Survive

/-! The exact half-open layer loss and the count of gaps no larger than 1/x. The alternate endpoint convention is admissible as well. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LagDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Sync Repetition
variable {V : Type} [Fintype V] {D : SimpleGraph V} {R k n : ℕ}
    {M A B b ε x : ℝ} {q : Sym2 V → ℝ → ℝ} {h τ s w : Sym2 V → ℝ} {a : Multiplier V}
    {S : Finset (Sym2 V)} {e : Sym2 V}

variable (hm : 0 < M) (hb : b ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h1 : A*ε ≤ 1/4) (h2 : (2*B*A+1)*ε < 1/2)
    (hq : ∀ e, Monotone (q e))
    (small : ∀ S, loopSet (above D w M) S → S.card ≤ k)
    (safe : ¬ Single D q w k b ε)
    (caps : Lag.Caps D w h τ q M A B a)

include hm hb ha hc h1 h2 hq small safe caps

theorem tight (hx : M < x) (l : loopSet (above D w x) S)
    (live : ∀ e ∈ S, x ≤ after D w M s a e) :
    ∀ e ∈ S, ∀ f ∈ S, |s e-s f| < 1/x := by
  have xp := hm.trans hx
  have span := Lag.span hb hq small safe xp hx.le l (ne l)
  have info (e) (he : e ∈ S) :=
    survive hm hb ha hq small safe caps (above_level hx.le l he).1 hx (live _ he)
  refine strict_span xp ha hc span h1 h2 S h τ s (fun e => q e (1/2))
    (fun e he => (info e he).1.1.le)
    (fun e he => (info e he).1.2.1.trans
      (mul_le_mul_of_nonneg_left (span_controls hq (ne l) he).1 ha))
    (fun e he => (info e he).1.2.2) ?_ ?_
  · intro e he f hf
    obtain ⟨u,v⟩ := (span_controls hq (ne l) he).2
    obtain ⟨c,d⟩ := (span_controls hq (ne l) hf).2
    rw [cycleSpan,abs_le]
    constructor <;> linarith
  · intro e he _
    have z := (info e he).2
    rw [←one_div,le_div_iff₀ (by positivity)]
    linarith only [z.1,z.2,h1]

theorem count (hx : M < x) {E : Fin n → Sym2 V} (ho : Sorted D s E)
    (hr : graphNullity D ≤ R) {J : Finset (Fin (n-1))}
    (hj : Shortest (gap (s ∘ E)) R J) (hd : ∀ i ∈ J, 0 < gap (s ∘ E) i)
    (cut : Sym2 V → Prop) [DecidablePred cut]
    (live : ∀ e ∈ cyclic (above D w M), x < level D w M e → ¬ cut e → x ≤ after D w M s a e) :
    (cycleRankAbove w (⊤ : D.Subgraph) x : ℝ) ≤
      (∑ e ∈ cyclic (above D w M), if cut e then (1:ℝ) else 0) +
      ∑ j ∈ J, if x < (gap (s ∘ E) j)⁻¹ then (1:ℝ) else 0 := by
  rw [Finset.sum_boole]
  apply rank_gaps ho hr hj hd w _ (hm.trans hx)
  intro S loop dis
  apply tight hm hb ha hc h1 h2 hq small safe caps hx loop
  intro e he
  obtain ⟨m,u⟩ := above_level hx.le loop he
  exact live e m u fun h => Finset.disjoint_left.mp dis he (Finset.mem_filter.mpr ⟨m,h⟩)

theorem printed (hx : M < x) {E : Fin n → Sym2 V} (ho : Sorted D s E)
    (hr : graphNullity D ≤ R) {J : Finset (Fin (n-1))}
    (hj : Shortest (gap (s ∘ E)) R J) (hd : ∀ i ∈ J, 0 < gap (s ∘ E) i) :
    (cycleRankAbove w (⊤ : D.Subgraph) x : ℝ) ≤
      ((J.filter fun j => gap (s ∘ E) j ≤ 1/x).card : ℝ) +
      ∑ e ∈ cyclic (above D w M),
        if after D w M s a e ≤ x ∧ x < level D w M e then (1:ℝ) else 0 := by
  have u := count hm hb ha hc h1 h2 hq small safe caps hx ho hr hj hd
    (fun e => after D w M s a e ≤ x ∧ x < level D w M e) (fun e _ hl h =>
      (lt_of_not_ge (fun z => h ⟨z,hl⟩)).le)
  rw [add_comm]
  refine u.trans (add_le_add le_rfl ?_)
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨m,z⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨m,?_⟩
  have u := (lt_div_iff₀ (hd i m)).mp (show x < 1/gap (s ∘ E) i by rwa [one_div])
  exact (le_div_iff₀ (hm.trans hx)).mpr (by linarith only [u])

end
end CoulombR12.LagDetails
