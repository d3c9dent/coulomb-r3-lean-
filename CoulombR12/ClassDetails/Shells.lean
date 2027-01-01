import CoulombR3.Section2.LocalTests
import CoulombR12.Passages.Occupied

/-! The half-open dyadic shells form a genuine partition of the whole time line, including the initial extension. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open LocalEdge

def levels (P : GroupSystem k) := Finset.range (⌈Real.logb 2 P.N⌉₊ + 1)

lemma direction {a b : ℕ} (h : a < b) : LocalEdge.dyadicScale b ≤ LocalEdge.dyadicScale a / 2 := by
  have g : (2:ℝ)^(a+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at g
  simpa only [LocalEdge.dyadicScale,div_eq_mul_inv,mul_inv] using inv_anti₀ (by positivity) g

lemma separated (e : LocalEdge P) : Pairwise (Disjoint on e.scaleWindow) := by
  intro a b ab
  apply Set.disjoint_left.mpr
  intro t u v
  rcases lt_or_gt_of_ne ab with h|h
  · exact (not_lt_of_ge (v.2.trans (direction h))) u.1
  · exact (not_lt_of_ge (u.2.trans (direction h))) v.1

theorem shell_sum (e : LocalEdge P) (h0 : P.t₀ = 0) (hn : 1 ≤ P.N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.real univ = ∑ m ∈ levels P, μ.real (e.scaleWindow m) := by
  have h : (⋃ m ∈ levels P, e.scaleWindow m) = univ := e.scaleWindow_cover h0 hn
  rw [←h]
  exact measureReal_biUnion_finset (fun _ _ _ _ hab => separated e hab)
    (fun m _ => e.scaleWindow_measurable h0 m)

theorem empty_late (e : LocalEdge P) (h0 : P.t₀ = 0) (hn : 1 ≤ P.N) {m : ℕ}
    (hm : m ∉ levels P) : e.scaleWindow m = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht => ?_
  have h : t ∈ ⋃ j ∈ levels P, e.scaleWindow j := by
    unfold levels; rw [e.scaleWindow_cover h0 hn]; trivial
  obtain ⟨j,g⟩ := mem_iUnion.mp h
  obtain ⟨v,w⟩ := mem_iUnion.mp g
  exact Set.disjoint_left.mp (separated e (show m ≠ j by rintro rfl; contradiction)) ht w

end
end CoulombR12.ClassDetails
