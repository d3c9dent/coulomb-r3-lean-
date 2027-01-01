import CoulombR12.Fork.Powers

/-! Costs at the two radii of the ordinary-fork estimate, with the powers printed in the manuscript. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ComparisonDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {N K L C D r R t b a η ρ T δ : ℝ}
set_option synthInstance.maxSize 8192

theorem fork (C : ℝ) (cn : 0 ≤ C) (hp : 0 < ρ) (hu : ρ ≤ 1) :
    let r := ρ ^ (1/100:ℝ)
    let R := ρ ^ (1/10:ℝ)
    C * (r^2 + R*(r^3)⁻¹ + ρ*r⁻¹*(R^4)⁻¹) ≤ 3*C*ρ^(1/100:ℝ) := by
  let r := ρ ^ (1/100:ℝ)
  have rp : 0 < r := by unfold r;positivity
  have ru : r ≤ 1 := Real.rpow_le_one hp.le hu (by norm_num)
  have r₀ : r^100 = ρ := by unfold r;rw [←Real.rpow_mul_natCast hp.le];norm_num
  have r₁ : ρ^(1/10:ℝ) = r^10 := by unfold r;rw [←Real.rpow_mul_natCast hp.le];norm_num
  have i : r^10*(r^3)⁻¹ = r^7 := by field_simp
  have l : ρ*r⁻¹*((r^10)^4)⁻¹ = r^59 := by rw [←r₀];field_simp
  have pow (k : ℕ) (h : 1 ≤ k) : r^k ≤ r := by
    simpa using pow_le_pow_of_le_one rp.le ru h
  change C * (r^2 + ρ^(1/10:ℝ)*(r^3)⁻¹ + ρ*r⁻¹*((ρ^(1/10:ℝ))^4)⁻¹) ≤ 3*C*r
  rw [r₁,i,l]
  have h := add_le_add (add_le_add (pow 2 (by decide)) (pow 7 (by decide))) (pow 59 (by decide))
  exact (mul_le_mul_of_nonneg_left h cn).trans_eq (by ring)

end
end CoulombR12.ComparisonDetails
