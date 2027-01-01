import CoulombR12.PieceDetails.FiberSum

/-! The small-tree bound by the revised list argument, simultaneously summed over any set of trees of the prescribed size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

theorem small_trees {K : ℕ} (hk : 10 ≤ K) {δ δ' : ℝ}
    (hd : 0 < δ) (hu : δ < 1/10) (hδ : δ < δ') (k : ℕ) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V)) {M : ℝ}, 0 < M →
    ∀ (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ r, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ s : Finset G.Subgraph, (∀ D ∈ s, D.Connected ∧ D.coe.IsAcyclic ∧ D.edgeSet.ncard ≤ k) →
    (∑ D ∈ s, ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e) ≤ N^(1+δ') := by
  intro r
  filter_upwards [bounded_sum.{u} hk hd hu hδ k] with B hB
  intro c hc
  filter_upwards [hB c hc] with N hN
  intro V _ G m F M hm w hw wl hp hs hz s ha
  apply (family w wl hp hs s (fun D hD => (ha D hD).1)).trans
  apply hN F hm w hw wl hp hz
  intro X hX
  exact (ha X.1.sub (Finset.mem_filter.mp hX).2).2

end
end CoulombR12.PieceDetails
