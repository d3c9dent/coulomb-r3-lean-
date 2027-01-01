import CoulombR12.GrowDetails.Forest

/-! The cap retains the full heavy-edge gain on a prescribed forest and loses at most the total negative contribution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GrowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {F E : Finset (Sym2 V)}
    {H J I T : G.Subgraph} {w : Sym2 V → ℝ} {N M η α b δ : ℝ} {K R g k r : ℕ}

lemma debt (N : ℝ) (w : Sym2 V → ℝ) (J : G.Subgraph) :
    loss N w J = ∑ e ∈ edges J, max 0 (-(Real.log (w e) / Real.log N)) := rfl

omit [Fintype V] in
lemma power_sum (S : Finset (Sym2 V)) (f : Sym2 V → ℝ) (hn : 0 < N) :
    N^(∑ e ∈ S, f e) = ∏ e ∈ S, N^(f e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.sum_insert he,Real.rpow_add hn,ih,Finset.prod_insert he]

/-- The designated tree need not be a maximum spanning tree. -/
theorem heavy (hn : 1 < N) (hm : 1 ≤ M)
    (p : ∀ e ∈ J.edgeSet, 0 < w e)
    (sub : T ≤ J) (hv : T.verts = J.verts) (ht : T.coe.IsAcyclic)
    (keep : E ⊆ edges T) (large : ∀ e ∈ E, N^η ≤ w e) :
    N^(η*E.card - loss N w J) ≤ capFactor M w J * ∏ e ∈ edges J, w e := by
  have np := one_pos.trans hn
  let v := fun e => (if e ∈ E then η else 0) - negContrib N w e
  have exponent : η*E.card - loss N w J = ∑ e ∈ edges J, v e := by
    have hx : (edges J).filter (fun e => e ∈ E) = E := by
      ext
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun he => mono_edges sub (keep he)
    unfold v
    rw [Finset.sum_sub_distrib,←Finset.sum_filter,hx,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  let scale := fun e => if e ∈ edges T then (1:ℝ) else min 1 (M/w e)
  have cap : ∏ e ∈ edges J, scale e ≤ capFactor M w J := by
    have eq : ∏ e ∈ edges J, scale e = ∏ e ∈ edges J \ edges T, min 1 (M/w e) := by
      rw [←Finset.prod_sdiff (mono_edges sub)]
      have z : ∏ e ∈ edges T, scale e = 1 :=
        Finset.prod_eq_one fun e he => by simp [scale,he]
      rw [z,mul_one]
      exact Finset.prod_congr rfl fun e he => by simp [scale,(Finset.mem_sdiff.mp he).2]
    rw [eq]
    exact forest (one_pos.trans_le hm) p hv.ge ht
  rw [exponent,power_sum _ _ np]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (Finset.prod_nonneg fun e he =>
    (p _ ((Set.Finite.mem_toFinset _).mp he)).le))
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg np.le _)
  intro e he
  have pe := p e ((Set.Finite.mem_toFinset _).mp he)
  by_cases m : e ∈ E
  · rw [show scale e = 1 by simp [scale,keep m], one_mul]
    apply le_trans _ (large e m)
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (by simpa [v,m] using sub_le_self η (negContrib_nonneg N w e))
  · simp only [v,m,↓reduceIte,zero_sub]
    refine (rpow_neg_negContrib_le hn w pe).trans ?_
    unfold scale
    split
    · rw [one_mul]; exact min_le_right ..
    · rw [min_mul_of_nonneg _ _ pe.le,one_mul,div_mul_cancel₀ _ pe.ne']
      exact le_min (min_le_right ..) ((min_le_left ..).trans hm)

end
end CoulombR12.GrowDetails
