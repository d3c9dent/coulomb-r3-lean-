import CoulombR12.LagDetails.Level

/-! A maximizing cycle controls b_e h_e. Above the clipped threshold the surviving multiplier must be radial. -/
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

include hb small safe in
theorem no_test (l : loopSet (above D w M) S) :
    low w S * cycleSpan q S (ne l) ≤ ε := by
  rw [low_eq w (ne l),mul_comm]
  by_contra! bad
  obtain ⟨u,v⟩ := loop_above l
  exact safe ⟨S,u,small S l,fun e he => hb.trans_lt (v e he),ne l,bad⟩

include hm hb ha hq small safe in
theorem peak (he : e ∈ cyclic (above D w M)) (z : h e ≤ A*(q e (3/4)-q e (1/4))) :
    level D w M e * h e ≤ A*ε := by
  obtain ⟨S,l,m,eq⟩ := maximizing he
  have t := z.trans (mul_le_mul_of_nonneg_left (span_controls hq (ne l) m).1 ha)
  have p := (hm.trans (range he).1).le
  apply le_trans (mul_le_mul_of_nonneg_left t p)
  rw [mul_left_comm,←eq]
  exact mul_le_mul_of_nonneg_left (no_test hb small safe l) ha

def after (D : SimpleGraph V) (w : Sym2 V → ℝ) (M : ℝ) (s : Sym2 V → ℝ)
    (a : Multiplier V) (e : Sym2 V) : ℝ :=
  level D w M e / a.val e (s e)

include hm caps in
lemma unclipped (he : e ∈ cyclic (above D w M)) (hx : M < x)
    (lt : x ≤ after D w M s a e) :
    Central q h τ A B e ∧ 1 + |s e-τ e|/h e ≤ a.val e (s e) := by
  apply caps e he
  have p : 0 < a.val e (s e) := one_pos.trans_le (a.one _ _)
  have z := (le_div_iff₀ p).mp lt
  rw [lt_div_iff₀ hm,mul_comm]
  exact (mul_lt_mul_of_pos_right hx p).trans_le (z.trans (range he).2)

include hm hb ha hq small safe caps in
theorem survive (he : e ∈ cyclic (above D w M)) (hx : M < x)
    (lt : x ≤ after D w M s a e) :
    Central q h τ A B e ∧
    x*(h e + |s e-τ e|) ≤ level D w M e * h e ∧ level D w M e * h e ≤ A*ε := by
  obtain ⟨c,r⟩ := unclipped hm caps he hx lt
  refine ⟨c,?_,peak hm hb ha hq small safe he c.2.1⟩
  have u := (div_le_iff₀ c.1).mp (show |s e-τ e|/h e ≤ a.val e (s e)-1 by linarith)
  have p : 0 < a.val e (s e) := one_pos.trans_le (a.one _ _)
  have z := (le_div_iff₀ p).mp lt
  linarith only [mul_le_mul_of_nonneg_left u (hm.trans hx).le,
    mul_le_mul_of_nonneg_right z c.1.le]

include hm caps in
theorem strict (he : e ∈ cyclic (above D w M)) (hx : M < x)
    (lt : x < after D w M s a e) :
    x*(h e + |s e-τ e|) < level D w M e * h e := by
  obtain ⟨c,r⟩ := unclipped hm caps he hx lt.le
  have u := (div_le_iff₀ c.1).mp (show |s e-τ e|/h e ≤ a.val e (s e)-1 by linarith)
  have p : 0 < a.val e (s e) := one_pos.trans_le (a.one _ _)
  have z := (lt_div_iff₀ p).mp lt
  linarith only [mul_le_mul_of_nonneg_left u (hm.trans hx).le,
    mul_lt_mul_of_pos_right z c.1]

end
end CoulombR12.LagDetails
