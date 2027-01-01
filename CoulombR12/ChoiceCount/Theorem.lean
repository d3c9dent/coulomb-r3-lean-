import CoulombR12.ChoiceCount.Count

/-! The labelled graph count of R12 (eq:countchoices). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

lemma labels (N n : ℕ) :
    (N.choose n:ℝ) * (n:ℝ)^n ≤ (Real.exp 1 * N)^n := by
  calc
    _ ≤ ((N:ℝ)^n / n.factorial) * ((n:ℝ)^n) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div n N) (by positivity)
    _ = (n:ℝ)^n / n.factorial * N^n := by ring
    _ ≤ _ := by
      rw [mul_pow,←Real.exp_natCast_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) _)
        (by positivity)

/-- Uniform in the settings and the number of stages.
The exponential base is the absolute constant 256 exp(1). -/
theorem countchoices (r : Coordinates.Range) (N n k L : ℕ) (h : n ≤ k+1) :
    (amount r N n k L:ℝ) ≤
      (Real.exp 1 * base r) * (1+(k:ℝ))^degree r *
      (1+(L:ℝ))^(2*r.g) * (256*Real.exp 1)^k * (N:ℝ)^n := by
  have f := (Nat.cast_le (α:=ℝ)).mpr (count r N n k L)
  push_cast at f
  have u := pow_le_pow_right₀ (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) h
  have l := labels N n
  rw [mul_pow] at l
  refine f.trans ((mul_le_mul_of_nonneg_right
    (l.trans (mul_le_mul_of_nonneg_right u (by positivity))) (by positivity)).trans_eq ?_)
  rw [pow_succ,add_comm (k:ℝ) 1,add_comm (L:ℝ) 1,mul_pow]
  ring

end
end CoulombR12.ChoiceCount
