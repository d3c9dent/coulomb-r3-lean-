import CoulombR12.TreeDetails.Branches
import CoulombR12.TreeDetails.Factorial

/-! Absorb the degree deficit in a constant per core vertex, retaining 1/h!. -/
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

def constant (U : ℝ) := 2*(U+101)*Real.exp (2+2*U)

theorem gap (rh : r ≤ h) (loss : (h:ℝ) - r ≤ 2+2*U) :
    (h.factorial:ℝ) ≤ (r.factorial:ℝ) * Real.exp (2+2*U)^h := by
  have c := Nat.factorial_mul_descFactorial (show h-r ≤ h from Nat.sub_le ..)
  rw [Nat.sub_sub_self rh] at c
  have p : h.factorial ≤ r.factorial * h^(h-r) :=
    c.ge.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  have z : (h.factorial:ℝ) ≤ (r.factorial:ℝ) * (h:ℝ)^(h-r) := by exact_mod_cast p
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg h)
    (show (h:ℝ) ≤ Real.exp h by linarith [Real.add_one_le_exp (h:ℝ)]) (h-r)).trans ?_
  rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul,Real.exp_le_exp,mul_comm,Nat.cast_sub rh]
  exact mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg h)

theorem by_height (rh : r ≤ h) (u : 0 ≤ U) (loss : (h:ℝ) - r ≤ 2+2*U) :
    (2*(U+101))^r / (r.factorial:ℝ) ≤ constant U ^ h / h.factorial := by
  have c : 1 ≤ 2*(U+101) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (pow_le_pow_right₀ c rh) (gap rh loss) (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  simp only [constant,mul_pow]
  ring

theorem priced (tr : D.IsTree) (hm : 0 < m) (hh : height D ≤ 101*m) (u : 0 ≤ U) :
    prob D m U ≤ constant U ^ height D / (height D).factorial := by
  by_cases hp : 0 < prob D m U
  · refine (factorial tr hm hh u).trans (by_height (comp_height D) u ?_)
    have s : ((height D - (comparisons D).card:ℕ):ℝ) ≤ 2+2*((∑ v, excess D v : ℕ):ℝ) := by
      exact_mod_cast branches tr
    rw [Nat.cast_sub (comp_height D)] at s
    linarith [deficit D hp]
  exact (le_of_not_gt hp).trans (by unfold constant; positivity)

end
end CoulombR12.TreeDetails
