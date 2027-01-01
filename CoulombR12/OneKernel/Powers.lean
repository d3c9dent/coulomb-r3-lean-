import CoulombR12.Fan.Scales

/-! The narrow and wide costs in encounter:oneW, with the full exponents obtained before adding any slack. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

lemma inverse (n : 1 ≤ N) (l : N^(-1/2-μ) ≤ p) (m : N^(-32*μ) ≤ q) :
    (p^2*q^3)⁻¹ ≤ N^(1+98*μ) := by
  have np := zero_lt_one.trans_le n
  have k := Real.rpow_pos_of_pos np (-1/2-μ)
  have j := Real.rpow_pos_of_pos np (-32*μ)
  have t := (one_div_le_one_div_of_le (mul_pos (pow_pos k 2) (pow_pos j 3))
    (mul_le_mul (pow_le_pow_left₀ k.le l 2) (pow_le_pow_left₀ j.le m 3)
      (by positivity) (by have := k.trans_le l; positivity)))
  rw [one_div,one_div] at t
  refine t.trans_eq ?_
  simp only [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_neg np.le]
  congr 1
  norm_num
  ring

lemma fourth (n : 1 ≤ N) (m : N^(-32*μ) ≤ q) (u : 30*μ ≤ 1) :
    (q^4)⁻¹ ≤ N^(1+98*μ) := by
  have np := zero_lt_one.trans_le n
  have j := Real.rpow_pos_of_pos np (-32*μ)
  have h := one_div_le_one_div_of_le (pow_pos j 4) (pow_le_pow_left₀ j.le m 4)
  rw [one_div,one_div] at h
  refine h.trans ?_
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_neg np.le]
  apply Real.rpow_le_rpow_of_exponent_le n
  norm_num
  linarith

lemma widen (n : 1 ≤ N) (m : 0 ≤ μ) (s : 0 ≤ C) :
    C*N^(1+98*μ) ≤ C*N^(1+200*μ) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n (by linarith)) s

end
end CoulombR12.OneKernel
