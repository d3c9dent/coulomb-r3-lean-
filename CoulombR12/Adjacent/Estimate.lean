import CoulombR12.Adjacent.Series

/-! R12 encounter:adj as an infinite series in the original speed parameters and with a numerical constant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Adjacent
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a d D u r s h j P : ℝ}

def term (u r s h j P : ℝ) (n : ℕ) :=
  let d := bin 1 n
  d * (Real.sqrt (r*s)*P/u) * min 1 ((u*min r s/(d*h*j))^(3/2:ℝ))

theorem adj (up : 0 < u) (rp : 0 < r) (sp : 0 < s) (hp : 0 < h) (jp : 0 < j)
    (pp : 0 ≤ P) :
    Summable (term u r s h j P) ∧
    (∑' n, term u r s h j P n) ≤ 8 * Real.sqrt (r*s) * P * min (1/u) (min r s/(h*j)) := by
  let a := u * min r s / (h*j)
  have p : 0 < a := by unfold a;positivity
  let c := Real.sqrt (r*s)*P/u
  have cn : 0 ≤ c := by unfold c; positivity
  have eq : term u r s h j P = fun i => c * price a (bin 1 i) := by
    funext i
    have e : u*min r s/(bin 1 i*h*j) = a/bin 1 i := by unfold a;ring
    simp only [term,price,e]
    unfold c
    ring
  obtain ⟨m,b⟩ := series p zero_lt_one
  rw [eq]
  refine ⟨m.mul_left c,?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left b cn).trans_eq ?_
  have e : min (1/u) (min r s/(h*j)) = min 1 a / u := by
    rw [←min_div_div_right up.le,show a/u = min r s/(h*j) by unfold a;field_simp]
  rw [e]
  unfold c
  ring

end
end CoulombR12.Adjacent
