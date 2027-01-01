import CoulombR3.Section2.ReduceSeed
import CoulombR12.Graph.Ranks

/-! Seed cost as an actual sum of negative logarithms. It decreases when passing from physical to larger graph weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SeedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph Sync Reduction
open Passages Marks Graph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w v : Sym2 V → ℝ}
    {k : ℕ} {N : ℝ} {J : G.Subgraph}

theorem actual (s : Seed N w k J) :
    (∑ e ∈ edges J, max 0 (-(Real.log (w e) / Real.log N))) ≤ 6/5 := s.2.2.2

theorem enlarge (hn : 1 < N) (s : Seed N w k J) (h : ∀ e ∈ J.edgeSet, w e ≤ v e) :
    Seed N v k J := by
  refine ⟨s.1,fun e he => (s.2.1 e he).trans_le (h e he),s.2.2.1,?_⟩
  refine le_trans (Finset.sum_le_sum ?_) s.2.2.2
  intro i hi
  have a : i ∈ J.edgeSet := by simpa [edges] using hi
  exact max_le_max le_rfl (neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log (s.2.1 i a) (h i a)) (Real.log_pos hn).le))

theorem many {k : ℕ} {a d : ℝ} (hn : 1 < N) (ap : 0 ≤ a)
    (sz : J.edgeSet.ncard ≤ k) (lo : ∀ e ∈ J.edgeSet, N^(-a) ≤ w e)
    (cost : a*k ≤ d) :
    loss N w J ≤ d := by
  refine (sparse_loss hn ap (w:=w) (edges J) (fun e he => lo e (by simpa [edges] using he))
    ((Finset.card_filter_le ..).trans ((card_edges J).le.trans sz))).trans ?_
  rwa [mul_comm]

theorem launch {a : ℝ} (hn : 1 < N) (ap : 0 ≤ a) (sz : J.edgeSet.ncard ≤ 302)
    (lo : ∀ e ∈ J.edgeSet, N^(-(2*a)) ≤ w e) :
    loss N w J ≤ 604*a :=
  many hn (by linarith) sz lo (by norm_num; linarith)

end
end CoulombR12.SeedMass
