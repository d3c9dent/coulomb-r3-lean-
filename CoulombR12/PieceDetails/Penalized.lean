import CoulombR12.PieceDetails.Series
import CoulombR12.PieceDetails.Charges

/-! Sum over all penalized trees, without a size restriction, by comparison with the completed list. -/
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

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)
variable {X Y Z : ConnStampedSubgraph G (Fin m)} {L : List (ConnStampedSubgraph G (Fin m))}

theorem favorable (h : Decomp X L) (tree : X.1.sub.coe.IsAcyclic)
    {M u : ℝ} (hm : 0 < M) (hu : 0 < u) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (hp : ∀ e j, 0 ≤ wl e j) (c B : ℝ) :
    weightP M c B u w wl X ≤ (L.map (weightP M c B u w wl)).prod := by
  rw [price h tree hm w hw,weightP,capFactor_eq_one_of_isAcyclic hm w _ tree
    (fun e _ => hw e),mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (price_sub h c B hu)))
    (edgeWeightProd_nonneg wl hp _)

theorem penalized {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    let g := firstRank (K:=K) (by omega) δ (-30)
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 V → Fin m → ℝ),
    (∀ e j, 0 ≤ wl e j) →
    let W : ConnStampedSubgraph G (Fin m) → ℝ := weightP M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ s : Finset (ConnStampedSubgraph G (Fin m)), (∀ X ∈ s, X.1.sub.coe.IsAcyclic) →
      (∑ X ∈ s, W X) ≤ 2*((g:ℝ)+1)*N^(1+δ) := by
  intro r g
  filter_upwards [from_thresholds.{u} hk hd hu,eventually_gt_atTop 1] with N h hn
  intro V _ G m F M c B hm w hw wl hp W hz s hs
  obtain ⟨L,hL,total⟩ := h F W (weightP_nonneg _ _ _ _ _ _ hp) hz s hs
  exact le_trans (Finset.sum_le_sum fun X hx => favorable (hL X hx)
    (hs X hx) hm (Real.log_pos hn) w hw wl hp c B) total

end
end CoulombR12.PieceDetails
