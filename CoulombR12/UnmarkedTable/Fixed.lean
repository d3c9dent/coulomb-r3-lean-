import CoulombR12.UnmarkedTable.Visits

/-! The exact P_f powers after the common inverse, the endpoint loss and, in the omitted case, one projected time bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnmarkedTable
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {N a b x y z v u w τ ξ δ j h r B L K C β ψ : ℝ}

open Passages
variable {μ : ℝ}

def fixedP (N μ : ℝ) := Marks.raw N (24*μ)

theorem omitted (np : 0 < N) :
    N^(-x+L) * N^(3*x/4) * N^(1+200*μ) * fixedP N μ ^ 4 =
      N^(-1-x/4+L+296*μ) := by
  rw [fixedP,Marks.raw,←Real.rpow_mul_natCast np.le]
  simp only [←Real.rpow_add np]
  congr 1
  push_cast
  ring

theorem fixed_small (np : 0 < N) :
    N^(-x+L) * N^(3*x/4) * fixedP N μ ^ 2 = N^(-1-x/4+L+48*μ) := by
  rw [fixedP,Marks.raw,←Real.rpow_mul_natCast np.le]
  simp only [←Real.rpow_add np]
  congr 1
  push_cast
  ring

lemma slack (mp : 0 < μ) (l : L ≤ μ) (h : 10^6*μ ≤ x) :
    -1-x/4+L+296*μ < -1-μ ∧ -1-x/4+L+48*μ < -1-μ := by
  constructor <;> linarith

end
end CoulombR12.UnmarkedTable
