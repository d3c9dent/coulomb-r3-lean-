import CoulombR12.GrowDetails.Heavy
import CoulombR12.PieceDetails.FiberSum

/-! Summing the entire stamp fibre of a prescribed connected graph, including the half-power cost. -/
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

variable {c B : ℝ} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

def price (c B N : ℝ) (k : ℕ) :=
  (k:ℝ)^2/(c^2*Real.log N)+4*Real.log N*(k:ℝ)^2/B^2 ≤ 1/2*Real.log N

lemma stamping (F : Finset (Sym2 V)) (X : Graph) :
    stampedRank F X.1 = seedRank29 F X.1.sub := by
  have hv := X.2.coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at hv
  unfold stampedRank edgeCount vertexCount distinguishedCount seedRank29 mark29
  rw [Nat.card_coe_set_eq]
  omega

lemma stamp_price (hc : 0 < c) (hb : 0 < B) (hn : 1 < N)
    (feeB : price c B N k) (X : Graph) (sz : edgeCount X.1 ≤ k) :
    N^(-(1/2:ℝ)) ≤ Real.exp (-penaltyS c B (Real.log N) X.1) := by
  have hl := Real.log_pos hn
  rw [Real.rpow_def_of_pos (one_pos.trans hn),Real.exp_le_exp,
      show Real.log N * -(1/2) = -(1/2*Real.log N) by ring,neg_le_neg_iff]
  refine (PieceDetails.one_price hl X).trans (le_trans ?_ feeB)
  calc
    _ ≤ PieceDetails.coefficient c B (Real.log N) * (k:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast sz) _)
        (by unfold PieceDetails.coefficient;positivity)
    _ = _ := by unfold PieceDetails.coefficient;ring

theorem rank_lower (F : Finset (Sym2 V)) (hc : 0 < c) (hb : 0 < B) (hn : 1 < N)
    (feeB : price c B N k) (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (hp : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (con : J.Connected) (sz : J.edgeSet.ncard ≤ k) :
    N^(-(1/2:ℝ)) * (capFactor M w J * ∏ e ∈ edges J, w e) ≤
      rankSum F (weightP (G:=G) M c B (Real.log N) w wl) (seedRank29 F J) := by
  let W := weightP (G:=G) M c B (Real.log N) w wl
  have nn := (capFactor_pos M w J).le
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (PieceDetails.unstamped w wl hp hs J con)
    (mul_nonneg (Real.rpow_nonneg (one_pos.trans hn).le _) nn)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ X : Graph with X.1.sub = J, W X) ?_ ?_
  · apply Finset.sum_le_sum
    intro X hx
    have eq := (Finset.mem_filter.mp hx).2
    have p := stamp_price hc hb hn feeB X (by rw [edgeCount_eq_ncard,eq];exact sz)
    unfold W weightP
    rw [eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p nn)
      (edgeWeightProd_nonneg wl hp _)
  · rw [rankSum,←Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro X hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [stamping,(Finset.mem_filter.mp hx).2]⟩
    · exact fun X _ _ => weightP_nonneg _ _ _ _ _ _ hp X

end
end CoulombR12.GrowDetails
