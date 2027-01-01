import CoulombR12.TreeDetails.Terminal

/-! Evaluate the nested sums over second layer, first layer and nonempty core. No division by a population size is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

variable {C : ℝ}

def value (C z : ℝ) := 4*C*z*Real.exp (z*Real.exp z)

lemma single (x : ℝ) :
    (∑' n : ℕ, x^n / n.factorial) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

lemma tail (x : ℝ) :
    (∑' n : ℕ, x^(n+1) / (n+1).factorial) = Real.exp x - 1 := by
  have e := (Real.summable_pow_div_factorial x).tsum_eq_zero_add
  rw [single] at e
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at e
  exact eq_sub_of_add_eq' e.symm

lemma inner_eq (z : ℝ) (h j : ℕ) :
    (∑' l : ℕ, (z*h)^j * (z*j)^l / (j.factorial*(l.factorial:ℝ))) =
      (z*Real.exp z*h)^j / j.factorial := by
  have f (l : ℕ) : (z*h)^j * (z*j)^l / (j.factorial*(l.factorial:ℝ)) =
      (z*h)^j/j.factorial * ((z*j)^l/l.factorial) := by ring
  simp_rw [f,tsum_mul_left,single]
  rw [mul_comm z (j:ℝ),Real.exp_natCast_mul]
  simp only [mul_pow]
  ring

lemma outer_eq (C z : ℝ) (h : ℕ) :
    (4*C*z)^h/h.factorial *
      (∑' j : ℕ, ∑' l : ℕ, (z*h)^j * (z*j)^l / (j.factorial*(l.factorial:ℝ))) =
      (value C z)^h / h.factorial := by
  simp_rw [inner_eq,single]
  rw [mul_comm _ (h:ℝ),Real.exp_natCast_mul,value,mul_pow]
  ring

theorem series (C z : ℝ) :
    (∑' h : ℕ, (4*C*z)^(h+1)/(h+1).factorial *
      (∑' j : ℕ, ∑' l : ℕ,
        (z*(h+1:ℕ))^j * (z*j)^l / (j.factorial*(l.factorial:ℝ)))) =
        Real.exp (4*C*z*Real.exp (z*Real.exp z)) - 1 := by
  simp_rw [outer_eq]
  exact tail _

end
end CoulombR12.TreeDetails
