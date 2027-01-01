import CoulombR12.TreeDetails.Stars

/-! The first, unrelaxed probability estimate for a fixed labelled tree. -/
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

lemma coupon (a : Tags D m) (ok : stampVariation (tagged D a) ≤ U) :
    (∑ v ∈ comparisons D, diff a v) ≤ ⌊(m:ℝ)*U⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_sum,mul_comm]
  have s := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (comparisons D)) (fun v _ _ => vertexVariation_nonneg (tagged D a) v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.trans ok) (Nat.cast_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => Nat.floor_le
    (mul_nonneg (vertexVariation_nonneg (tagged D a) v) (Nat.cast_nonneg _))

lemma by_count (D : SimpleGraph V) (m : ℕ) (U : ℝ) :
    ((feasible D m U).card : ℝ) ≤ count D m (comparisons D) ⌊(m:ℝ)*U⌋₊ := by
  rw [feasible,← Finset.sum_boole,count]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : stampVariation (tagged D a) ≤ U
  · simp only [h,ite_true,hit,one,coupon a h,le_refl]
  rw [ite_eq_right h]
  exact one_nn _ _

theorem binomial (tr : D.IsTree) (hm : 0 < m) (U : ℝ) :
    prob D m U ≤ 2^(comparisons D).card / (m:ℝ)^(comparisons D).card *
      ((⌊(m:ℝ)*U⌋₊+(comparisons D).card).choose (comparisons D).card:ℝ) := by
  have hp : 0 < Fintype.card (Tags D m) := by rw [tags_card]; positivity
  rw [prob,div_le_iff₀ (Nat.cast_pos.mpr hp),←div_pow]
  exact (by_count D m U).trans (stars tr hm _ (Finset.Subset.refl _) _)

end
end CoulombR12.TreeDetails
