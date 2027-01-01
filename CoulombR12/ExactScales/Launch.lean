import CoulombR12.ExactScales.Weight

/-! Exact phase-volume exponents, before adding the finite grid loss in the compiled launch test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

theorem medium (n : 0 < N) (x L : ℝ) :
    N^(-x+L) * (N^(-(0.499:ℝ)*(1-x)))^(2.03:ℝ) =
      N^(-1-0.01297*(1-x)+L) := by
  rw [←Real.rpow_mul n.le,←Real.rpow_add n]
  congr 1
  ring

theorem large (n : 0 < N) (e L : ℝ) :
    N^(-1+e+L) * (N^(-(0.001:ℝ)))^(2.03:ℝ) = N^(-1+e+L-0.00203) := by
  rw [←Real.rpow_mul n.le,←Real.rpow_add n]
  congr 1
  ring

end
end CoulombR12.ExactScales
