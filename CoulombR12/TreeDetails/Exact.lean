import CoulombR12.TreeDetails.TreeSeries

/-! R12 tree sum with its ceiling stamp count, integer cutoff and explicit constant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

theorem lemma_treesum (hz : 0 < z) (u : 0 ≤ U) (N c : ℝ) (hn : 3 ≤ N)
    (hc : 0 ≤ c) (l : c ≤ 1) :
    (∑ j ∈ Finset.Icc 1 ⌊1+100*c*Real.log N⌋₊, z^j / j.factorial *
        sizeMass (blockCount N) j U) ≤
      Real.exp (4*constant U*z*Real.exp (z*Real.exp z)) - 1 := by
  have hp := one_le_blockCount hn
  refine tree_series _ hp ?_ u hz.le
  intro n h
  refine (Finset.mem_Icc.mp h).2.trans ?_
  have a : Real.log N ≤ blockCount N := by unfold blockCount; exact Nat.le_ceil _
  have v := (log_pos_of_three_le hn).le
  have s : (1:ℝ) ≤ blockCount N := by exact_mod_cast hp
  have e : 1+100*c*Real.log N ≤ 101 * (blockCount N:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right l v]
  have f : (⌊1+100*c*Real.log N⌋₊:ℝ) ≤ 101 * (blockCount N:ℝ) :=
    (Nat.floor_le (by positivity)).trans e
  exact_mod_cast f

end
end CoulombR12.TreeDetails
