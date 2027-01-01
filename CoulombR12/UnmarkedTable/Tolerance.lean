import CoulombR12.UnmarkedTable.Visits
import CoulombR12.ExactScales.Pin

/-! For the printed P_x, both the visit radius and the smallness of the errors hold uniformly over the exponent x. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnmarkedTable
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {N a b x y z v u w τ ξ δ j h r B L K C β ψ : ℝ}

open Passages CoulombR3.Section3
variable {Q : ℝ}

def px (N x v : ℝ) := Marks.raw N (x/2+v/10)

theorem visit_px (n : 1 ≤ N) (qp : 0 < Q) (cp : 0 ≤ C)
    (q : Q⁻¹ ≤ C*N^(x-a)) (h : j-a ≤ v/5) :
    Marks.wide N (j/2) Q ≤ Real.sqrt C * px N x v := by
  have np := zero_lt_one.trans_le n
  unfold px Marks.raw
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg np.le _))
  rw [Marks.wide,mul_pow,radius_sq np qp,mul_pow,Real.sq_sqrt cp,
    ←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le,mul_inv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity))
    (by positivity)).trans ?_
  rw [show N⁻¹ * (C * N^(x-a)) * N^(j/2*(↑(2:ℕ):ℝ)) =
      C*(N^(-(1:ℝ)) * N^(x-a) * N^(j/2*(↑(2:ℕ):ℝ))) by
        rw [Real.rpow_neg np.le,Real.rpow_one];ring,
    ←Real.rpow_add np,←Real.rpow_add np]
  apply mul_le_mul_of_nonneg_left _ cp
  apply Real.rpow_le_rpow_of_exponent_le n
  push_cast
  linarith

theorem errors {ε : ℝ} (small : τ < v/10) (room : 3*β < v/10)
    (ep : 0 < ε) (cp : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      C*(Marks.raw N (x/2+τ) + boxScaleP0 N β) ≤ ε*px N x v := by
  filter_upwards [Route.constants (2*C/ε) (by positivity) small,
    Route.constants (2*C/ε) (by positivity) room,eventually_ge_atTop (1:ℝ)] with N i l n
  intro x xp
  have np := zero_lt_one.trans_le n
  have y : N^(3*β) ≤ N^(x/2)*N^(3*β) :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow n (by positivity))
  rw [px,Marks.raw,Marks.raw,boxScaleP0,Real.rpow_add np,Real.rpow_add np (x/2) τ,
    Real.rpow_add np (-(1/2)) (x/2+v/10),Real.rpow_add np (x/2) (v/10)]
  rw [div_mul_eq_mul_div,div_le_iff₀ ep] at i l
  linarith only [mul_le_mul_of_nonneg_left i
    (by positivity : 0 ≤ N^(-(1/2:ℝ))*N^(x/2)),
    mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ N^(-(1/2:ℝ))*N^(x/2)),
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ C*N^(-(1/2:ℝ)))]

end
end CoulombR12.UnmarkedTable
