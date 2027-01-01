import CoulombR3.Section2.RankPaper

/-! Apply the deletion estimate under the cover assumption for hosts with positive edge count only. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ProjectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
set_option synthInstance.maxSize 8192

open SimpleGraph
variable {V : Type u} {S : Type v} {G : SimpleGraph V} [Fintype V] [Fintype S]

theorem deletion
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ConnStampedSubgraph G S) (J : ι → ConnStampedSubgraph G S)
    (X : ι → Set (Sym2 V)) (p : ℕ) (hp : 1 ≤ p)
    (hcard : Fintype.card ι = p + 1)
    (hJ : IsExactCover H p J)
    (hJedge : ∀ i, (J i : StampedSubgraph G S).sub.edgeSet =
        (H : StampedSubgraph G S).sub.edgeSet \ X i)
    (hXsub : ∀ i, X i ⊆ (H : StampedSubgraph G S).sub.edgeSet)
    (hXdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hXcover : Set.iUnion X = (H : StampedSubgraph G S).sub.edgeSet)
    (lam0 : ℝ) (hlam0 : 0 ≤ lam0)
    (W : ConnStampedSubgraph G S → ℝ) (hW : ∀ H, 0 ≤ W H)
    (hQ : PaperCover (penalizedWeight lam0 W)) :
    (W H) ^ p ≤
      ∏ i, Real.exp (-(lam0 * (edgeCount (J i : StampedSubgraph G S) : ℝ) / (p : ℝ))) *
        W (J i) := by
  let U := fun K : ConnStampedSubgraph G S => if 1 ≤ edgeCount K.1 then W K else 0
  have hn (K) : 0 ≤ U K := by unfold U; split; exact hW K; exact le_rfl
  have hc : SatisfiesExactCover (penalizedWeight lam0 U) := by
    intro L _ K q B hq cov
    by_cases e : 1 ≤ edgeCount K.1
    · simp only [penalizedWeight,U,ite_eq_left e,ite_eq_left (cov.2.1 _)]
      exact hQ K q B e hq cov
    · rw [penalizedWeight,show U K = 0 from ite_eq_right e,mul_zero,zero_pow (by omega : q ≠ 0)]
      exact Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _)
  have hposI : 0 < Fintype.card ι := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hposI
  have e := (hJ.2.1 i).trans (edgeCount_le_of_le (hJ.1 i))
  have eq (j) : U (J j) = W (J j) := ite_eq_left (hJ.2.1 j)
  simpa only [eq,show U H = W H from ite_eq_left e] using
    exactCover_weighted_pow_le H J X p hp hcard hJ hJedge hXsub hXdisj hXcover lam0 hlam0 U hn hc

end
end CoulombR12.ProjectionDetails
