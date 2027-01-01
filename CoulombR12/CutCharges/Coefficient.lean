import CoulombR3.Section2.RoughActualDensity

/-! The two log weights and the ordered factors for the chart count, Jacobian and pair of reciprocal velocity densities. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CutCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
open scoped RealInnerProductSpace Interval
variable {a b L δ R A q : ℝ}
set_option synthInstance.maxSize 8192

def cubes (R H : ℝ) := (12*R*(1+H)+1)^3
def factor (A L q : ℝ) := (A*L^q)^2

theorem coefficient (C A L q : ℝ) (lp : 0 < L) (dp : 0 < δ) :
    C * factor A L q * (δ^8)⁻¹ =
      (C*A^2)*L^(2*q)*δ^(-3:ℝ)*δ^(-3:ℝ)*δ^(-2:ℝ) ∧
    (C*A^2)*L^(2*q)*δ^(-3:ℝ)*δ^(-3:ℝ)*δ^(-2:ℝ) =
      (C*A^2)*L^(2*q)*δ^(-8:ℝ) := by
  have h : C * factor A L q * (δ^8)⁻¹ = (C*A^2)*L^(2*q)*δ^(-8:ℝ) := by
    rw [factor,mul_pow,←Real.rpow_mul_natCast lp.le,Real.rpow_neg dp.le]
    norm_num
    rw [mul_comm q,mul_assoc C]
    exact Or.inl rfl
  have d : (C*A^2)*L^(2*q)*δ^(-3:ℝ)*δ^(-3:ℝ)*δ^(-2:ℝ) =
      (C*A^2)*L^(2*q)*δ^(-8:ℝ) := by
    rw [mul_assoc,←Real.rpow_add dp,mul_assoc,←Real.rpow_add dp]
    norm_num
  exact ⟨h.trans d.symm,d⟩

end
end CoulombR12.CutCharges
