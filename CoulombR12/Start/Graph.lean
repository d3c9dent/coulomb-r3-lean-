import CoulombR12.Start.Encode

/-! One envelope works for every rank at once. We use this uniform
bound for the union event and need no union penalty in the rank index. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Reduction Counting Start
namespace CoulombR12.Opening
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {n m k g : ℕ}
  {N M R C L A B t r u ζ δ ξ : ℝ} {w : Sym2 V → ℝ} {J : Finset (Sym2 V)}

variable {wl : Sym2 V → Fin m → ℝ}

def tree (w : Sym2 V → ℝ) (N : ℝ) (p : Record V k) :=
  ∏ e ∈ mainEdges p, fee N (w e)

def bound (w : Sym2 V → ℝ) (N : ℝ) (k : ℕ) :=
  ∑ p : Record V k, tree w N p

lemma tree_nn (p : Record V k) (hn : 0 ≤ N) (nn : ∀ e, 0 ≤ w e) :
    0 ≤ tree w N p :=
  Finset.prod_nonneg fun e _ => mul_nonneg (nn e) (by split <;> positivity)

theorem group (hn : 1 ≤ N) (hz : ζ ≤ rate) (nn : ∀ e, 0 ≤ w e)
    (pos : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (hg : Two w N) (hj : ∀ e ∈ J, N^heavy ≤ w e)
    {H : G.Subgraph} (h : H ∈ graphs G J m g) (A B : ℝ) :
    N^(rate*g) * (∑ X ∈ Pins.stampFibre (inRank J g) H, weightP (N^ζ) A B (Real.log N) w wl X) ≤
      ∏ e ∈ edges (kruskalForest w H), fee N (w e) := by
  obtain ⟨X,r,rfl⟩ := represented h
  have a := costs hg X J (fun e _ => hj e)
  rw [r] at a
  have n := zero_lt_one.trans_le hn
  have b := stamps_estimate (M:=N^ζ) (A:=A) (B:=B) (P:=inRank J g)
    (show X.1.sub.Connected from X.2) pos hs (Real.log_nonneg hn)
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (tree_cost hn hz nn _ _ a.1 a.2)

theorem uniform (hn : 1 ≤ N) (hz : ζ ≤ rate) (nn : ∀ e, 0 ≤ w e)
    (pos : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (hg : Two w N) (hj : ∀ e ∈ J, N^heavy ≤ w e)
    (r : g ≤ k) (G : SimpleGraph V) (A B : ℝ) :
    N^(rate*g) * rankSum J (weightP (G:=G) (N^ζ) A B (Real.log N) w wl) g ≤ bound w N k := by
  let f := weightP (G:=G) (N^ζ) A B (Real.log N) w wl
  have q : rankSum J f g = ∑ H ∈ graphs G J m g, ∑ X ∈ Pins.stampFibre (inRank J g) H, f X := by
    refine Eq.trans ?_ (Pins.split_graph (inRank J g) f)
    unfold rankSum
    apply Finset.sum_congr rfl
    intro X _
    by_cases h : stampedRank J X.1 = g <;> simp [inRank,h]
  change _ * rankSum J f g ≤ _
  rw [q,Finset.mul_sum,← Finset.sum_attach,bound]
  obtain ⟨b,h,e⟩ := records G J m w r
  refine Finset.sum_le_sum_of_injOn b h.injOn (Finset.subset_univ _) ?_ ?_
  · intro H _
    rw [tree,e]
    exact group hn hz nn pos hs hg hj H.property A B
  · exact fun p _ _ => tree_nn p (by linarith) nn

theorem hit {K : ℕ} (hk : 2 ≤ rate*K) (hd : δ ≤ 1/10)
    (hn : 1 ≤ N) (hz : ζ ≤ rate) (nn : ∀ e, 0 ≤ w e)
    (pos : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (hg : Two w N) (hj : ∀ e ∈ J, N^heavy ≤ w e)
    (r : g ≤ k) (G : SimpleGraph V)
    (h : N^(rankThreshold K δ g) ≤ rankSum J (weightP (G:=G) (N^ζ) A B (Real.log N) w wl) g) :
    N^(1+δ) ≤ bound w N k := by
  have p := zero_lt_one.trans_le hn
  refine (Real.rpow_le_rpow_of_exponent_le hn (lower hk hd g)).trans ?_
  rw [Real.rpow_add p,mul_comm]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (uniform hn hz nn pos hs hg hj r G A B)
end
end CoulombR12.Opening
