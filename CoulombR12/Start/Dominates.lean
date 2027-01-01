import CoulombR12.Start.Graph
import CoulombR12.Leaves.Mean

/-! Compare record by record. Only off-diagonal values enter, even
if an arbitrary physical edge is used for diagonal labels. -/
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

variable {μ : Measure PhasePoint} {y : V → PhasePoint} {u₀ : Leaves.Kernel μ}

def Dominates (u₀ : Leaves.Kernel μ) (y : V → PhasePoint) (N : ℝ) (w : Sym2 V → ℝ) :=
  ∀ i j, i ≠ j → ENNReal.ofReal (fee N (w s(i,j))) ≤ u₀.f (y j,y i)

theorem record_le (hn : 0 ≤ N) (nn : ∀ e, 0 ≤ w e) (u : Dominates u₀ y N w)
    (p : Record V k) : ENNReal.ofReal (tree w N p) ≤ Leaves.record u₀ p y := by
  rw [tree,ENNReal.ofReal_prod_of_nonneg,mainEdges,
    Finset.prod_image (Sym2.map.injective Subtype.val_injective).injOn]
  · unfold Leaves.record Leaves.Kernel.product
    apply Finset.prod_le_prod₀ (fun _ _ => bot_le)
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have a : p.2.1.1.Adj i j := SimpleGraph.mem_edgeFinset.mp he
      exact u i.val j.val (fun h => a.ne (Subtype.ext h))
  · intro e _
    exact mul_nonneg (nn e) (by split <;> positivity)

theorem envelope_le (hn : 0 ≤ N) (nn : ∀ e, 0 ≤ w e) (u : Dominates u₀ y N w)
    (k : ℕ) : ENNReal.ofReal (bound w N k) ≤ Leaves.cover u₀ V k y := by
  rw [bound,ENNReal.ofReal_sum_of_nonneg (fun p _ => tree_nn p hn nn)]
  exact Finset.sum_le_sum (fun p _ => record_le hn nn u p)
end
end CoulombR12.Opening
