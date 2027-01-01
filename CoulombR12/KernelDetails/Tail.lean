import CoulombR12.KernelDetails.Single

/-! Integrating the displaced cubic kernel on the positive half-line, including the speed parameter v. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

theorem shifted (ap : 0 < a) (vp : 0 < v) (rn : 0 ≤ r)
    (cn : 0 ≤ C) (qp : 0 < q) (qp' : 0 < q') :
    ENNReal.ofReal (C/(q*q')) *
      (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (((a+r/v+s)^3)⁻¹)) ≤
    ENNReal.ofReal (C*v^2 / (q*q'*(v*a+r)^2)) := by
  have p : 0 < a+r/v := by positivity
  have d : (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (((a+r/v+s)^3)⁻¹)) ≤
      ENNReal.ofReal (((a+r/v)^2)⁻¹) := by
    refine le_trans ?_ (lintegral_inv_add_abs_pow_three_le p 0)
    refine (setLIntegral_mono' measurableSet_Ici ?_).trans (setLIntegral_le_lintegral _ _)
    intro s ms
    simp only [zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ s from ms),le_refl]
  refine (mul_le_mul (le_refl _) d zero_le zero_le).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show a+r/v = (v*a+r)/v by field_simp,div_pow,inv_div,div_mul_div_comm]

lemma joint_scale (qp : 0 < q) (qp' : 0 < q') (p p' : ℝ) :
    q*q' * max (p/q') (p'/q) = max (p*q) (p'*q') := by
  rw [mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

end
end CoulombR12.KernelDetails
