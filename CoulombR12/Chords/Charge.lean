import CoulombR12.Chords.Relative
import CoulombR12.Chords.Level

/-! Relative cap identity with a potentially heavy prescribed deletion inside the designated subgraph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks CoulombR3.Section3
open FirstEquality (High retained mapped_edges mapped_le mapped_cap)
variable {V : Type} [Fintype V] {G B T D : SimpleGraph V} {w : Sym2 V → ℝ}
    {x M N ζ : ℝ} {H : G.Subgraph} {J : H.coe.Subgraph}
variable [DecidableEq V]
variable {D₀ : SimpleGraph H.verts} {Y : List (Sym2 H.verts)}
    (s : D₀ ≤ H.coe) (tree : D₀.IsTree)
    (res : D₀ ⊓ J.spanningCoe = restoreBridges J.spanningCoe Y)
    (high : High H.coe (D₀ ⊔ J.spanningCoe) (w ∘ embedEdge H) M)

lemma retaining (D₀ : SimpleGraph H.verts) (J : H.coe.Subgraph) :
    retained H (D₀ ⊔ J.spanningCoe) = retained H D₀ ∪ edges (J.map H.hom) := by
  rw [mapped_edges,retained,retained,←Finset.image_union]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset,edgeSet_sup,Set.mem_union,Subgraph.edgeSet_spanningCoe,
    Finset.mem_union,edges,Set.Finite.mem_toFinset]

include s tree res high in
theorem difference (l : M < x) :
    cycleRankAbove w H x = cycleRankAbove w (J.map H.hom) x +
      ((edges H \ (retained H D₀ ∪ edges (J.map H.hom))).filter fun e => x < w e).card := by
  have u := relative_card (sup_le s J.spanningCoe_le) high l
  rwa [above_rank le_sup_right (span_rank tree Y res),spanning,FirstEquality.mapped_rank,
    retaining] at u

include s tree res high in
theorem log_cap (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    negLogCap M w H = negLogCap M w (J.map H.hom) +
      ∑ e ∈ edges H \ (retained H D₀ ∪ edges (J.map H.hom)), max 0 (Real.log (w e / M)) := by
  let U := edges H \ (retained H D₀ ∪ edges (J.map H.hom))
  have a : ∀ e ∈ (J.map H.hom).edgeSet, 0 ≤ w e :=
    fun e m => b _ (Subgraph.edgeSet_mono (mapped_le J) m)
  rw [negLogCap_eq_integral _ p _ _ b,negLogCap_eq_integral _ p _ _ a]
  trans ∫ x in Ioi M, (cycleRankAbove w (J.map H.hom) x : ℝ) / x +
    ∑ e ∈ U, (if x < w e then (1:ℝ) else 0) / x
  · refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x l
    dsimp only
    rw [difference s tree res high l,Nat.cast_add,add_div,← Finset.sum_div,Finset.sum_boole]
  have u := integrableOn_finset_sum_Ioi U (fun e x => (if x < w e then (1:ℝ) else 0) / x)
    M (fun _ _ => integrableOn_indicator_inv_Ioi p)
  rw [integral_add (integrable_rank _ _ p) u,
    setIntegral_finset_sum_Ioi U _ M (fun e _ => integrableOn_indicator_inv_Ioi p)]
  congr 1
  exact Finset.sum_congr rfl fun e c => integral_indicator_inv_Ioi p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp c).1))

include s tree res high in
theorem charge (p : 0 < M) (b : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    let X := edges H \ (retained H D₀ ∪ edges (J.map H.hom))
    capFactor M w H * (∏ e ∈ X, w e) = capFactor M w (J.map H.hom) * ∏ e ∈ X, min (w e) M := by
  dsimp only
  unfold capFactor
  rw [log_cap s tree res high p b,neg_add,Real.exp_add,mul_assoc,←Finset.sum_neg_distrib,
    Real.exp_sum,←Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e c => FirstEquality.cap_log p
    (b e ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp c).1))

end
end CoulombR12.Chords
