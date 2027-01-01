import CoulombR12.GrowDetails.Prefix

/-! Uniform bounds for every intermediate graph with the same parameters and the same rank controls as l:grow. -/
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

theorem exposures (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ks : 1 ≤ k) (ht : 0 < η) (hb : 0 < b) (ha : 0 < α) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α < 1/10^7*((g:ℝ)+1)^(-4:ℤ) →
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) {M : ℝ}, 1 ≤ M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ I : G.Subgraph, Seed N w k I → ∀ J E, Prefix N η α b w g k I J E →
    J.edgeSet.ncard ≤ k+2+(g+1)*k+E.card ∧ k+2+(g+1)*k+E.card ≤ lim g k η-k ∧
    (∑ e ∈ edges J \ edges I, negContrib N w e) ≤ 400*((g:ℝ)+1)^3*α ∧ loss N w J < 3/2 ∧
    Chain F J w wl N M c B η δ K E.card ∧ seedRank29 F J < g ∧ E.card < ⌈100/η⌉₊ := by
  intro g R small
  obtain ⟨δ',l,r⟩ := exists_between hu
  have gr : 4*g ≤ R := (rank_range29 hk hd hu).2.2
  filter_upwards [stops_of_control hk hd l r (lim g k η),eventually_gt_atTop (0:ℝ),
    PieceDetails.remove (lim g k η) (zero_lt_one : (0:ℝ)<1)] with B st bp pay
  intro c hc
  filter_upwards [st c hc,eventually_gt_atTop (1:ℝ),pay c hc] with N z hn q
  intro V _ G F M hm w hw m wl hp hs ctrl I seed J E p
  have stop := z F hm w hw wl hp hs ctrl
  obtain ⟨con,hold,sz,H,path,sub⟩ := before hn ha hb ht ks small stop seed p
  obtain ⟨T,D,t,s,rr,ee⟩ := Enlargement.invariant hn ha hb ht small stop seed path
  obtain ⟨size,lossH,added⟩ := size_cost s ha small seed.2.2.2 rr ee
  have cost := (loss_mono N w sub).trans_lt lossH
  have pos : ∀ e ∈ J.edgeSet, 0 < w e := fun e he => s.pos e (Subgraph.edgeSet_mono sub he)
  have sizeJ := (Set.ncard_le_ncard (Subgraph.edgeSet_mono sub)).trans size
  have rank := (stop _ con pos sizeJ cost).1
  have paid : price c B N (lim g k η) := by simpa [price] using q
  have h := chain hk hd hu hc bp hn hm ht paid wl hp hs ctrl con pos sizeJ cost.le hold
    (show seedRank29 F J ≤ R by omega)
  have er : E.card < ⌈100/η⌉₊ := by
    have u : η*E.card ≤ 3+δ := h.2.2.2.2
    have v : (E.card:ℝ) < 100/η := (lt_div_iff₀ ht).mpr (by linarith)
    exact_mod_cast v.trans_le (Nat.le_ceil (100/η))
  refine ⟨sz,room er.le _ _,?_,cost,h,rank,er⟩
  have sub' : edges J \ edges I ⊆ edges H \ edges I := Finset.sdiff_subset_sdiff (mono_edges sub) le_rfl
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub' (fun e _ _ => negContrib_nonneg N w e))
  rw [Enlargement.added s.sub]
  linarith

end
end CoulombR12.GrowDetails
