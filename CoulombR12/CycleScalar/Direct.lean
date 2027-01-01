import CoulombR12.CycleFunds.Gross

/-! Scalar estimate for the density branch, allowing a negative span exponent. -/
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

lemma ratio (nn : 1 ≤ N) (tp : 0 ≤ τ) (ip : 0 ≤ i) (m : χ/2-1/6 ≤ i)
    (l : N^(-(1/3:ℝ)) ≤ q) : (q+raw N (χ/2+τ))/q ≤ 2*N^(i+τ) := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le l
  rw [div_le_iff₀ qp,two_mul,add_mul]
  refine add_le_add (le_mul_of_one_le_left qp.le (Real.one_le_rpow nn (by positivity))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left l (Real.rpow_nonneg np.le _))
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

lemma inverse (np : 0 < N) (bp : 0 < b) (gap : N^(-h) ≤ D*b) :
    b⁻¹ ≤ D*N^h := by
  apply (inv_le_iff_one_le_mul₀ bp).mpr
  rw [mul_right_comm]
  rw [Real.rpow_neg np.le] at gap
  have z := mul_le_mul_of_nonneg_right gap (Real.rpow_pos_of_pos np h).le
  rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos np _).ne'] at z

theorem direct (nn : 1 ≤ N) (tp : 0 ≤ τ) (ip : 0 ≤ i) (m : χ/2-1/6 ≤ i)
    (l : N^(-(1/3:ℝ)) ≤ q) (bp : 0 < b) (dp : 0 ≤ D) (jp : 0 ≤ J) (lp : 0 ≤ L)
    (gain : 8*J*L ≤ N^τ) (gap : N^(-h) ≤ D*b) :
    openFee N J L b q (raw N (χ/2+τ)) ≤ D/4*N^(h+i+2*τ-1) := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le l
  have s := ratio nn tp ip m l
  have u := inverse np bp gap
  calc
    _ ≤ J*L*(D*N^h*N⁻¹)*(2*N^(i+τ)) := by
      unfold openFee
      have t : 0 ≤ raw N (χ/2+τ) := by unfold raw;positivity
      gcongr
    _ = D/4*(8*J*L)*N^h*N⁻¹*N^(i+τ) := by ring
    _ ≤ D/4*N^τ*N^h*N⁻¹*N^(i+τ) := by gcongr
    _ = _ := by
      rw [show h+i+2*τ-1=τ+h+(-1)+(i+τ) by ring]
      simp only [Real.rpow_add np,Real.rpow_neg_one]
      ring

end
end CoulombR12.CycleScalar
