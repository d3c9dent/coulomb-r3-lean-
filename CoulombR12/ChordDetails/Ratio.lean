import CoulombR12.Chords.Charge

/-! The cap quotient for every retained subgraph carrying all upper-level connections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ChordDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3

open SimpleGraph Sync Reduction Reduction.Blocks
open FirstEquality (High retained mapped_edges mapped_le mapped_cap)
open Chords
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
  {H : G.Subgraph} {B : H.coe.Subgraph} {x M : ℝ}
  (high : High H.coe B.spanningCoe (w ∘ embedEdge H) M)

lemma identified (B : H.coe.Subgraph) :
    retained H B.spanningCoe = edges (B.map H.hom) := by
  rw [mapped_edges,retained]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset,Subgraph.edgeSet_spanningCoe,edges,Set.Finite.mem_toFinset]

include high

theorem split_rank (l : M < x) :
    cycleRankAbove w H x = cycleRankAbove w (B.map H.hom) x +
      ((edges H \ edges (B.map H.hom)).filter fun e => x < w e).card := by
  have h := relative_card B.spanningCoe_le high l
  rwa [Chords.spanning,FirstEquality.mapped_rank,identified] at h

theorem delta (l : M < x) :
    cycleRankAbove w H x - cycleRankAbove w (B.map H.hom) x =
      ((edges H \ edges (B.map H.hom)).filter fun e => x < w e).card := by
  rw [split_rank high l,Nat.add_sub_cancel_left]

theorem integrate (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    negLogCap M w H = negLogCap M w (B.map H.hom) +
      ∑ e ∈ edges H \ edges (B.map H.hom), max 0 (Real.log (w e / M)) := by
  let U := edges H \ edges (B.map H.hom)
  have a : ∀ e ∈ (B.map H.hom).edgeSet, 0 ≤ w e :=
    fun e m => b _ (Subgraph.edgeSet_mono (mapped_le B) m)
  rw [negLogCap_eq_integral _ p _ _ b,negLogCap_eq_integral _ p _ _ a]
  trans ∫ x in Ioi M, (cycleRankAbove w (B.map H.hom) x : ℝ) / x +
    ∑ e ∈ U, (if x < w e then (1:ℝ) else 0) / x
  · refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x l
    dsimp only
    rw [split_rank high l,Nat.cast_add,add_div,← Finset.sum_div,Finset.sum_boole]
  have u := integrableOn_finset_sum_Ioi U (fun e x => (if x < w e then (1:ℝ) else 0) / x)
    M (fun _ _ => integrableOn_indicator_inv_Ioi p)
  rw [integral_add (integrable_rank _ _ p) u,
    setIntegral_finset_sum_Ioi U _ M (fun e _ => integrableOn_indicator_inv_Ioi p)]
  congr 1
  exact Finset.sum_congr rfl fun e c => integral_indicator_inv_Ioi p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp c).1))

theorem ratio (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    let X := edges H \ edges (B.map H.hom)
    capFactor M w H / capFactor M w (B.map H.hom) * (∏ e ∈ X, w e) =
      ∏ e ∈ X, min (w e) M := by
  dsimp only
  unfold capFactor
  rw [integrate high p b,neg_add,Real.exp_add,mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    ←Finset.sum_neg_distrib,Real.exp_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e c => FirstEquality.cap_log p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp c).1))

end
end CoulombR12.ChordDetails
