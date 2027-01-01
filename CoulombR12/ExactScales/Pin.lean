import CoulombR12.ExactScales.Weight
import CoulombR12.ChordData.Sharp

/-! The original launch:pinrad exponent with both phase errors, uniform relative to the stated N^(-0.4992) tolerance. -/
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

open CoulombR3.Section3
def depth (d : ℝ) := -1/2+d+α₀/2+Initial.ud

theorem pinrad {X w : ℝ} (n : 1 ≤ N) (rn : 0 ≤ r)
    (e : N^(-α₀) ≤ w) (val : r*q ≤ Pins.scaleBudget N d w)
    (m : N^(-Initial.ud) ≤ u) (v : u ≤ s+2*boxScaleP0 N δ)
    (bound : min 1 s ≤ q) (err : X ≤ r + 2*boxScaleP0 N δ)
    (small : 4 * boxScaleP0 N δ ≤ N^(-Initial.ud)) :
    X ≤ 2*N^(depth d) + 2*boxScaleP0 N δ := by
  have np := zero_lt_one.trans_le n
  have i : N^(-Initial.ud) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos n (by norm_num [Initial.ud])
  have g : N^(-Initial.ud)/2 ≤ q := by
    apply le_trans _ bound
    apply le_min <;> linarith
  have o : (N^(-Initial.ud)/2)*r ≤ N^(-1/2+d+α₀/2) := by
    rw [mul_comm]
    apply ((mul_le_mul_of_nonneg_left g rn).trans val).trans
    rw [Pins.scaleBudget,Real.rpow_add np (-1/2+d) (α₀/2)]
    have y := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) e
      (show (-1/2:ℝ) ≤ 0 by norm_num)
    rw [←Real.rpow_mul np.le,show -α₀*(-1/2) = α₀/2 by ring] at y
    exact mul_le_mul_of_nonneg_left y (by positivity)
  refine err.trans (add_le_add ?_ le_rfl)
  rw [depth,Real.rpow_add np]
  rw [Real.rpow_neg np.le] at o
  have g₁ : 0 < N^Initial.ud := by positivity
  field_simp at o
  rw [show (-1+2*d+α₀)/2 = -1/2+d+α₀/2 by ring] at o
  linarith

theorem pin_uniform (d δ ε : ℝ) (dp : d ≤ 1/100000) (u : 3*δ ≤ 1/10000)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, 4*boxScaleP0 N δ ≤ N^(-Initial.ud) ∧
      2*N^(depth d) + 2*boxScaleP0 N δ ≤ ε*N^(-(0.4992:ℝ)) := by
  have z : depth d < -(0.4992:ℝ) := by
    unfold depth Initial.ud α₀ β₀ γ₀
    norm_num
    linarith
  have s : -(1/2:ℝ)+3*δ < -(0.4992:ℝ) := by linarith
  have x : -(1/2:ℝ)+3*δ < -Initial.ud := by unfold Initial.ud; linarith
  filter_upwards [Route.constants 4 (by norm_num) x,
    Route.constants (4/ε) (by positivity) s,Route.constants (4/ε) (by positivity) z,
    eventually_gt_atTop (0:ℝ)] with N a b c p
  rw [boxScaleP0,←Real.rpow_add p]
  field_simp at b c
  rw [show (-1+2*3*δ)/2 = -(1/2)+3*δ by ring] at b
  exact ⟨a,by linarith⟩

end
end CoulombR12.ExactScales
