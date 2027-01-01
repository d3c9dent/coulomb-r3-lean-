import CoulombR12.LagDetails.Trimming

/-! Integration at the actual maximal cycle levels, including zero gaps and the logarithmic inequality for positive gaps. -/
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

def radius (D : SimpleGraph V) (w : Sym2 V → ℝ) (M : ℝ) (e : Sym2 V) :=
  (4*level D w M e)⁻¹

lemma inverse (he : e ∈ cyclic (above D w M)) (hm : 0 < M) :
    0 < radius D w M e ∧
    (4 * radius D w M e)⁻¹ = level D w M e ∧
    (4 * (radius D w M e + |Lag.offset (radius D w M e) (a.val e (s e))-0|))⁻¹ =
      after D w M s a e := by
  have hp := hm.trans (range he).1
  have ap : 0 < a.val e (s e) := one_pos.trans_le (a.one _ _)
  have p : 0 < radius D w M e := by unfold radius;positivity
  refine ⟨p,?_,?_⟩
  · unfold radius
    field_simp
  · rw [Lag.absorb p (a.one _ _),after,radius]
    field_simp

include hm hb ha hc h1 h2 hq small safe caps

/-- Integrate with the same b_e. For the integral we may use (b_e/a_e,b_e]
since the level estimate was proved with a non-strict survival condition. -/
theorem integrate (hr : graphNullity D ≤ R) (hw : ∀ e, 0 ≤ w e) :
    Lag.Estimate D w R k M a := by
  have top : above D w M ≤ D := Subgraph.spanningCoe_le _
  refine ⟨cyclic_bound _ _ ((rank_mono top).trans hr) small,?_⟩
  intro n s E ho J hj
  let U := cyclic (above D w M)
  let d := radius D w M
  have hp (e) (he : e ∈ U) : 0 < d e := (inverse (s:=s) (a:=a) he hm).1
  have nn (i : Fin (n-1)) : 0 ≤ gap (s ∘ E) i := sub_nonneg.mpr
    (ho.2.2 (by change i.val ≤ i.val+1; omega))
  by_cases hd : ∀ i ∈ J, 0 < gap (s ∘ E) i
  swap
  · push Not at hd
    obtain ⟨i,hi,h⟩ := hd
    rw [Finset.prod_eq_zero hi (by rw [le_antisymm h (nn i),mul_zero,min_eq_right zero_le_one])]
    exact mul_nonneg (capFactor_pos _ _ _).le
      (Finset.prod_nonneg (fun e _ => zero_le_one.trans (a.one e (s e))))
  have eq : (∏ e ∈ U, a.val e (s e)) =
      ∏ e ∈ U, (1 + |Lag.offset (d e) (a.val e (s e)) - 0| / d e) :=
    Finset.prod_congr rfl fun e he => (Lag.ratio (hp e he) (a.one e _)).symm
  rw [eq]
  refine lemma_2_10_lags_integration hm w _ (fun e _ => hw e) U d (fun _ => 0)
    (fun e => Lag.offset (d e) (a.val e (s e))) hp J _ (fun j _ => nn j) ?_
  intro x hx
  apply count hm hb ha hc h1 h2 hq small safe caps hx ho hr hj hd
  intro e he he' cut
  obtain ⟨_,ub,lb⟩ := inverse (s:=s) (a:=a) he hm
  by_contra! lt
  exact cut ⟨lb.trans_lt lt,he'.le.trans_eq ub.symm⟩

theorem logarithm (hr : graphNullity D ≤ R) (hw : ∀ e, 0 ≤ w e)
    {E : Fin n → Sym2 V} (ho : Sorted D s E)
    {J : Finset (Fin (n-1))} (hj : Shortest (gap (s ∘ E)) R J)
    (hd : ∀ i ∈ J, 0 < gap (s ∘ E) i) :
    -Real.log (capFactor M w (⊤ : D.Subgraph)) ≤
      -(∑ j ∈ J, Real.log (min 1 (M*gap (s ∘ E) j))) +
      ∑ e ∈ cyclic (above D w M), Real.log (a.val e (s e)) := by
  have est := integrate hm hb ha hc h1 h2 hq small safe caps hr hw
  have p (i) (hi : i ∈ J) := lt_min one_pos (mul_pos hm (hd i hi))
  have q₀ (e : Sym2 V) : 0 < a.val e (s e) := one_pos.trans_le (a.one _ _)
  have h := Real.log_le_log (Finset.prod_pos p) (est.lag s E ho J hj)
  rw [Real.log_mul (capFactor_pos _ _ _).ne' (Finset.prod_pos (fun i _ => q₀ i)).ne',
      Real.log_prod (fun i hi => (p i hi).ne'),Real.log_prod (fun i _ => (q₀ i).ne')] at h
  linarith only [h]

end
end CoulombR12.LagDetails
