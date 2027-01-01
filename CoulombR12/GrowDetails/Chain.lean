import CoulombR12.GrowDetails.Kept
import CoulombR12.GrowDetails.Price

/-! From the exact spanning-tree gain and the complete stamp fibre to the two numerical stop bounds. -/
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

/-- The four terms on the rank-control line, with the original exponents. -/
def Chain (F : Finset (Sym2 V)) (J : G.Subgraph) (w : Sym2 V → ℝ)
    (wl : Sym2 V → Fin m → ℝ) (N M c B η δ : ℝ) (K h : ℕ) :=
  let j := seedRank29 F J
  let z := rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j
  let mass := capFactor M w J * ∏ e ∈ edges J, w e
  z ≤ N^rankThreshold K δ j ∧ N^(-(1/2:ℝ))*mass ≤ z ∧ N^(η*h-2) ≤ N^(-(1/2:ℝ))*mass ∧
    -2 ≤ rankThreshold K δ j ∧ η*h ≤ 3+δ

theorem chain (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hm : 1 ≤ M) (ht : 0 < η)
    (feeB : price c B N k) (wl : Sym2 V → Fin m → ℝ)
    (hp : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (ctrl : ∀ j ≤ R, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N^rankThreshold K δ j)
    (con : J.Connected) (p : ∀ e ∈ J.edgeSet, 0 < w e) (sz : J.edgeSet.ncard ≤ k)
    (neg : loss N w J ≤ 3/2) (hold : Holds N η w J E) (rank : seedRank29 F J ≤ R) :
    Chain F J w wl N M c B η δ K E.card := by
  obtain ⟨T,tj,tv,tree,keep,large⟩ := hold
  have gain := heavy hn hm p tj tv tree.isAcyclic keep large
  have h : N^(η*E.card-2) ≤ N^(-(1/2:ℝ))*(capFactor M w J * ∏ e ∈ edges J, w e) := by
    have np := one_pos.trans hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left gain (Real.rpow_nonneg np.le _))
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have lower := rank_lower (M:=M) F hc hb hn feeB w wl hp hs con sz
  have upper := ctrl _ rank
  have q : η*E.card-2 ≤ rankThreshold K δ (seedRank29 F J) :=
    le_of_not_gt fun h' => (Real.rpow_lt_rpow_of_exponent_lt hn h').not_ge
      ((h.trans lower).trans upper)
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  have z := anti.antitone (Nat.zero_le (seedRank29 F J))
  rw [show rankThreshold K δ 0 = 1+δ by simp [rankThreshold]] at z
  exact ⟨upper,lower,h,by linarith [show 0 ≤ η*E.card by positivity],by linarith⟩

end
end CoulombR12.GrowDetails
