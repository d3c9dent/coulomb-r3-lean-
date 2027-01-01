import CoulombR3.Section2.Selection

/-! Multiplication by a strictly positive weight cancels the extension denominator. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

omit [DecidableEq S] in
theorem extension (F : Finset (Sym2 V)) (W : ConnStampedSubgraph G S → ℝ) (n : ℕ)
    (H : ConnStampedSubgraph G S) (j : ℕ) (hp : 0 < W H) :
    W H * extensionWeight F W n H j =
      ∑ J : ConnStampedSubgraph G S,
        if (H : StampedSubgraph G S) ≤ (J : StampedSubgraph G S) ∧
            edgeCount (J : StampedSubgraph G S) ≤ n ∧
            stampedRank F (J : StampedSubgraph G S) =
              stampedRank F (H : StampedSubgraph G S) + j then W J else 0 := by
  rw [extensionWeight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split
  · exact mul_div_cancel₀ _ hp.ne'
  · exact mul_zero _

lemma count (n : ℕ) : (2^n-1)+(n+1) ≤ (n+1)*2^n := by
  have a : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
  have h := Nat.mul_le_mul_left n a
  rw [add_mul,one_mul]
  omega

end
end CoulombR12.RankDetails
