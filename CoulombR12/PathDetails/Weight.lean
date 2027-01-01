import CoulombR12.Fan.Scales

/-! Exact product gain from at least half as many strong edges as paths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

theorem exponent : (β₀ / 2 - 301 * α₀) * (m₀ : ℝ) = 5.96388 := by
  norm_num [α₀,β₀,γ₀,m₀]

theorem strong_weight
    {ι : Type*} [DecidableEq ι] (N : ℝ) (hN : 1 < N)
    (D S : Finset ι) (w : ι → ℝ)
    (hS : S ⊆ D) (hSc : m₀ ≤ 2 * S.card) (hDc : D.card ≤ 301 * m₀)
    (hstrong : ∀ e ∈ S, N ^ β₀ ≤ w e)
    (hpresent : ∀ e ∈ D, N ^ (-α₀) ≤ w e)
    :
    N ^ (2 : ℝ) < N ^ (5.96388 : ℝ) ∧
    N ^ (5.96388 : ℝ) = (N ^ β₀) ^ ((m₀ : ℝ) / 2) * (N ^ (-α₀)) ^ (301 * (m₀ : ℝ)) ∧
    (N ^ β₀) ^ ((m₀ : ℝ) / 2) * (N ^ (-α₀)) ^ (301 * (m₀ : ℝ)) ≤ ∏ e ∈ D, w e := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hpresent' : ∀ e ∈ D \ S, N ^ (-α₀) ≤ w e :=
    fun e he => hpresent e (Finset.mem_sdiff.mp he).1
  have hlow := tree_weight_lower N β₀ α₀ D S w hN0 β₀_pos.le α₀_pos.le
    hS hstrong hpresent'
  have hScR : (m₀ : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcast : (m₀ : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSc
    linarith
  have hDS : ((D \ S).card : ℝ) ≤ (301 * m₀ : ℝ) := by
    have hsub : (D \ S).card ≤ D.card :=
      Finset.card_le_card (Finset.sdiff_subset (s := D) (t := S))
    exact_mod_cast hsub.trans hDc
  have he : N ^ (5.96388 : ℝ) = (N ^ β₀) ^ ((m₀ : ℝ) / 2) *
      (N ^ (-α₀)) ^ (301 * (m₀ : ℝ)) := by
    rw [← Real.rpow_mul hN0.le,← Real.rpow_mul hN0.le,← Real.rpow_add hN0,← exponent]
    congr 1
    ring
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num), he, ?_⟩
  rw [← he,← exponent]
  apply le_trans _ hlow
  apply Real.rpow_le_rpow_of_exponent_le hN.le
  linarith only [mul_le_mul_of_nonneg_left hScR β₀_pos.le,
    mul_le_mul_of_nonpos_left hDS (neg_nonpos.mpr α₀_pos.le)]

end
end CoulombR12.PathDetails
