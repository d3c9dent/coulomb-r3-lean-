import CoulombR12.DensityDetails.Radial

/-! Exact half-line integral of the model weight at every nonnegative threshold. -/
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

lemma power_identity (y : ℝ) (hy : 0 ≤ y) :
    (y+1)^(-3:ℝ) = ((1+y)^3)⁻¹ := by
  rw [add_comm,Real.rpow_neg (by positivity),show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

lemma integrable (B A : ℝ) (hm : 0 ≤ M) :
    IntegrableOn (fun y : ℝ => B*A/(1+y)^3) (Ioi M) := by
  have g := integrableOn_add_rpow_Ioi_of_lt (show (-3:ℝ) < -1 by norm_num)
    (show -(1:ℝ) < M by linarith)
  refine IntegrableOn.congr_fun (g.const_mul (B*A)) (fun y hy => ?_) measurableSet_Ioi
  rw [power_identity y (hm.trans (le_of_lt hy)), div_eq_mul_inv]

theorem tail (B A : ℝ) (hm : 0 ≤ M) :
    (∫ y : ℝ in Ioi M, B*A/(1+y)^3) = B*A/(2*(1+M)^2) := by
  have hp : 0 < 1+M := by positivity
  have e : (∫ y : ℝ in Ioi M, B*A/(1+y)^3) =
      ∫ z : ℝ in Ioi (1+M), B*A*z^(-3:ℝ) := by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (1:ℝ)
        (f:=(Ioi (1+M)).indicator fun z : ℝ => B*A*z^(-3:ℝ))]
    apply integral_congr_ae
    filter_upwards with y
    by_cases ym : M < y
    · rw [indicator_of_mem (mem_Ioi.mpr ym),
        indicator_of_mem (mem_Ioi.mpr (add_lt_add_right ym 1)),
        add_comm 1 y,power_identity y (hm.trans ym.le),
        div_eq_mul_inv,add_comm y]
    · simp [indicator,ym]
  rw [e,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hp,
    show (-3+1:ℝ) = -2 by norm_num,Real.rpow_neg hp.le,
    show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  field_simp

end
end CoulombR12.DensityDetails
