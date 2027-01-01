import CoulombR12.SeparatedLaunch.Saving

/-! The exact intermediate exponent for the separated two-test launch, retaining both speeds and the declared tolerance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open LaunchPrice (Bin fine cut base pay)
open SeparatedLaunch (weight cutoffRadius)
open LaunchTest (tolerance)

/-- The last, large phase shell, with the time and velocity integrated jointly.
The exponent is the manuscript exponent before using the slack in the launch gain. -/
theorem launch (i j : Bin n C) (n₁ : 1 ≤ (n:ℝ)) (fi : fine i) :
    j.p * (n:ℝ)^(10*ud-0.000000000001) / (j.p^3*i.q*j.q) =
      weight i j * ((cutoffRadius n)⁻¹ * tolerance n) ∧
    weight i j * ((cutoffRadius n)⁻¹ * tolerance n) ≤
      ((base n)⁻¹)^2 * (n:ℝ)^(11*ud-0.000000000001) ∧
    ((base n)⁻¹)^2 * (n:ℝ)^(11*ud-0.000000000001) ≤ pay n := by
  have np := zero_lt_one.trans_le n₁
  have b := (LaunchPrice.positive np).1
  have c := (LaunchPrice.positive np).2.1
  have t := j.pp
  have u := j.qp
  have v := i.qp
  have w : (cutoffRadius n)⁻¹ * tolerance n = (n:ℝ)^(10*ud-0.000000000001) := by
    rw [cutoffRadius,tolerance,← Real.rpow_neg np.le,← Real.rpow_add np]
    congr 1
    ring
  rw [w]
  refine ⟨?_,?_,?_⟩
  · unfold weight
    field_simp
  · have d : cut n * (base n)^2 ≤ i.q*j.p^2*j.q := by
      refine (mul_le_mul fi.1 (pow_le_pow_left₀ b.le j.prod 2) (sq_nonneg _) v.le).trans ?_
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [sq];exact mul_le_of_le_one_right u.le j.top) (by positivity)
    have m : weight i j ≤ (cut n * (base n)^2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr d
    refine (mul_le_mul_of_nonneg_right m (by positivity :
      0 ≤ (n:ℝ)^(10*ud-0.000000000001))).trans_eq ?_
    rw [mul_inv,← inv_pow,mul_comm (cut n)⁻¹,mul_assoc,cut,← Real.rpow_neg np.le,
      ← Real.rpow_add np]
    congr 2
    ring
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁
      (show 11*ud-0.000000000001 ≤ -ud by norm_num [ud])) (sq_nonneg _)

end
end CoulombR12.SpanDetails
