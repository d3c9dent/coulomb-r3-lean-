import CoulombR12.Lag.Gaps

/-! Integrating the level count gives the clipped inequality of Lemma l:lags, including zero gaps and graph supports with isolated vertices. -/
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

lemma cyclic_info {e : Sym2 V} (m : e ∈ cyclic (above D w M)) :
    e ∈ D.edgeSet ∧ M < w e := mem_above.mp
  ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1)

structure Estimate (D : SimpleGraph V) (w : Sym2 V → ℝ) (R k : ℕ) (M : ℝ) (a : Multiplier V) :
    Prop where
  count : (cyclic (above D w M)).card ≤ R*k
  lag : ∀ {n : ℕ} (s : Sym2 V → ℝ) (E : Fin n → Sym2 V), Sorted D s E →
    ∀ J, Shortest (gap (s ∘ E)) R J →
    (∏ j ∈ J, min 1 (M * gap (s ∘ E) j)) ≤ capFactor M w (⊤ : D.Subgraph) *
      ∏ e ∈ cyclic (above D w M), a.val e (s e)

theorem integrated (hr : graphNullity D ≤ R) (hm : 0 < M) (hb : b ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h1 : A*ε ≤ 1/4) (h2 : (2*B*A+1)*ε < 1/2) (hw : ∀ e, 0 ≤ w e)
    (hq : ∀ e, Monotone (q e))
    (small : ∀ S, loopSet (above D w M) S → S.card ≤ k)
    (safe : ¬ Single D q w k b ε) (caps : Caps D w h τ q M A B a) :
    Estimate D w R k M a := by
  have top : above D w M ≤ D := Subgraph.spanningCoe_le _
  refine ⟨cyclic_bound _ _ ((rank_mono top).trans hr) small,?_⟩
  intro n s E ho J hj
  let U := cyclic (above D w M)
  let d := ρ M w h s a
  have hp (e) (he : e ∈ U) : 0 < d e := width_pos (hm.trans (cyclic_info he).2) _ _ _
  have nn (i : Fin (n-1)) : 0 ≤ gap (s ∘ E) i := sub_nonneg.mpr
    (ho.2.2 (by change i.val ≤ i.val+1; omega))
  by_cases hd : ∀ i ∈ J, 0 < gap (s ∘ E) i
  swap
  · push Not at hd
    obtain ⟨i,hi,hi'⟩ := hd
    rw [Finset.prod_eq_zero hi (by rw [le_antisymm hi' (nn i),mul_zero,min_eq_right zero_le_one])]
    exact mul_nonneg (capFactor_pos _ _ _).le
      (Finset.prod_nonneg (fun e _ => zero_le_one.trans (a.one e (s e))))
  have eq : (∏ e ∈ U, a.val e (s e)) =
      ∏ e ∈ U, (1 + |offset (d e) (a.val e (s e)) - 0| / d e) :=
    Finset.prod_congr rfl fun e he => (ratio (hp e he) (a.one e _)).symm
  rw [eq]
  refine lemma_2_10_lags_integration hm w _ (fun e _ => hw e) U d (fun _ => 0)
    (fun e => offset (d e) (a.val e (s e))) hp J _ (fun j _ => nn j) ?_
  intro x hx
  rw [Finset.sum_boole]
  exact rank_gaps ho hr hj hd w (U.filter (fun e => lost M w h s a e x))
    (hm.trans hx) (intact hm hb ha hc h1 h2 hq small safe caps hx)

theorem payment {H : G.Subgraph} (est : Estimate H.spanningCoe w R k M a) :
    Payment H w a R M (cyclic (above H.spanningCoe w M)) := @est.lag

end
end CoulombR12.Lag
