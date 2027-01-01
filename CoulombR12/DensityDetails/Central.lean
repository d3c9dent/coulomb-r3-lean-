import CoulombR12.DensityDetails.Tail

/-! Comparison constants for the full unit interval and a one-sided half-interval. In the last bound the actual central mass can be substituted. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

theorem core (B A : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ y : ℝ in Icc 0 u, B*A/(1+y)^3) = B*A/2 - B*A/(2*(1+u)^2) := by
  have g := intervalIntegral.integral_interval_add_Ioi
    (integrable B A (show (0:ℝ) ≤ 0 by rfl)) (integrable B A hu)
  rw [intervalIntegral.integral_of_le hu,tail B A hu,tail B A le_rfl,
    add_zero,one_pow,mul_one] at g
  rw [integral_Icc_eq_integral_Ioc]
  exact eq_sub_of_add_eq g

theorem unit (B A : ℝ) :
    (∫ y : ℝ in Icc 0 1, B*A/(1+y)^3) = 3/8 * (B*A) := by
  rw [core B A zero_le_one]; ring

theorem half (B A : ℝ) :
    (∫ y : ℝ in Icc 0 (1/2), B*A/(1+y)^3) = 5/18 * (B*A) := by
  rw [core B A (by norm_num)]; ring

theorem relative (bp : 0 ≤ B) (ap : 0 ≤ A) (mp : 0 < M) :
    (∫ y : ℝ in Ioi M, B*A/(1+y)^3) ≤
      (4/3)/M^2 * (∫ y : ℝ in Icc 0 1, B*A/(1+y)^3) ∧
    (∫ y : ℝ in Icc 0 1, B*A/(1+y)^3) =
      27/20 * (∫ y : ℝ in Icc 0 (1/2), B*A/(1+y)^3) := by
  rw [tail B A mp.le,unit,half]
  constructor
  · rw [show 4/3/M^2*(3/8*(B*A)) = B*A/(2*M^2) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le (by linarith) _) (by norm_num))
  · ring

theorem paid (bp : 0 ≤ B) (ap : 0 ≤ A) (mp : 0 < M)
    (central : (∫ y : ℝ in Icc 0 (1/2), B*A/(1+y)^3) ≤ c*w) :
    (∫ y : ℝ in Ioi M, B*A/(1+y)^3) ≤ (9/5)/M^2*(c*w) := by
  obtain ⟨e,h⟩ := relative bp ap mp
  rw [h,←mul_assoc,show 4/3/M^2*(27/20) = 9/5/M^2 by ring] at e
  exact e.trans (mul_le_mul_of_nonneg_left central (by positivity))

end
end CoulombR12.DensityDetails
