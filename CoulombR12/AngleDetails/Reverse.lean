import CoulombR12.AngleDetails.Weight

/-! All intermediate ratios giving the lower bound N⁻³χ on the deflection at occurrence of the interval test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

variable (p : LocalTestParams)

theorem reverse (ap : 0 < A) (cp : 0 < C) :
    ∀ᶠ N : ℝ in atTop, ∀ Q θ w : ℝ, 0 < Q → 0 ≤ θ →
      N^(1-4*p.chi)*Q^2 ≤ w → w ≤ C*(Real.log N / A) * (N*Q^2*θ^2) →
      N^(-(3*p.chi)) ≤ θ ∧
      N^(-(6*p.chi)) ≤ A/(C*Real.log N) * N^(-(4*p.chi)) ∧
      A/(C*Real.log N) * N^(-(4*p.chi)) ≤ A*w/(C*Real.log N*N*Q^2) ∧
      A*w/(C*Real.log N*N*Q^2) ≤ θ^2 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_log_lt_power
    (show 0 < 2*p.chi by linarith [p.chi_pos]) (show 0 < C/A by positivity)]
    with N hn margin Q θ w qp θp lo hi
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have g : N^(-(6*p.chi)) ≤ A/(C*Real.log N) * N^(-(4*p.chi)) := by
    have h : N^(-(2*p.chi)) ≤ A/(C*Real.log N) := by
      rw [Real.rpow_neg np.le]
      field_simp
      field_simp at margin
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg np.le _))
    rw [←Real.rpow_add np,show -(2*p.chi)+ -(4*p.chi) = -(6*p.chi) by ring]
  have l : A/(C*Real.log N) * N^(-(4*p.chi)) ≤ A*w/(C*Real.log N*N*Q^2) := by
    rw [sub_eq_add_neg,Real.rpow_add np,Real.rpow_one] at lo
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lo ap.le) (by positivity))
    exact le_of_eq (by field_simp)
  have u : A*w/(C*Real.log N*N*Q^2) ≤ θ^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi ap.le)
      (by positivity : 0 ≤ C*Real.log N*N*Q^2)).trans_eq ?_
    field_simp
  refine ⟨?_,g,l,u⟩
  have q : (N^(-(3*p.chi)))^2 ≤ θ^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul np.le]
    push_cast
    rw [show -(3*p.chi)*2 = -(6*p.chi) by ring]
    exact g.trans (l.trans u)
  exact le_of_sq_le_sq q θp

end
end CoulombR12.AngleDetails
