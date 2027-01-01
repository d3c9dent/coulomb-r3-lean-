import CoulombR12.CycleScalar.Direct

/-! The persistent branch retains a squared velocity gain, and long paths absorb the reinserted bridge error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleScalar
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open FirstEquality (power power_plus power_le)
open CycleBins (openFee heldFee)
open CycleGuide (tol)
open Passages.Marks (raw)
variable {N x y z J L w p q r u b i D χ τ h e t v : ℝ} {n : ℕ}

theorem held (np : 0 < N) (jp : 0 ≤ J) (qp : 0 ≤ q) (gain : J*(L+1)^2 ≤ N^τ)
    (u : q+raw N (χ/2+τ) ≤ (L+1)*N^(-e)) :
    heldFee J q (raw N (χ/2+τ)) ≤ N^(χ-2*e+3*τ-1) := by
  let T := -(1/2:ℝ)+(χ/2+τ)
  have p : 0 < raw N (χ/2+τ) := Real.rpow_pos_of_pos np _
  calc
    _ ≤ J*(raw N (χ/2+τ)*((L+1)*N^(-e)))^2 := by unfold heldFee;gcongr
    _ = J*(L+1)^2 * ((N^T*N^(-e))^2) := by unfold T raw; ring
    _ ≤ N^τ * ((N^T*N^(-e))^2) := mul_le_mul_of_nonneg_right gain (sq_nonneg _)
    _ = _ := by
      rw [←Real.rpow_add np,sq,←Real.rpow_add np,←Real.rpow_add np]
      congr 1;unfold T;ring

theorem bridge (nn : 1 ≤ N) (c : 8 ≤ N^τ)
    (room : 3*v+e ≤ χ/2) (d : N^(-e) ≤ D) :
    2*boxScaleP0 N v ≤ D/4*raw N (χ/2+τ) := by
  have np := zero_lt_one.trans_le nn
  unfold raw
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right d (by norm_num : (0:ℝ)≤4))
    (Real.rpow_pos_of_pos np _).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<4),boxScaleP0,
    show (2:ℝ)*(N^(-(1/2:ℝ))*N^(3*v))*4 = 8*(N^(-(1/2:ℝ))*N^(3*v)) from by ring]
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
  rw [←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

end
end CoulombR12.CycleScalar
