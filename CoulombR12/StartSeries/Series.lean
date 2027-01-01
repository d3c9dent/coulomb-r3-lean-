import CoulombR12.Start.Dominates

/-! The series over the number of vertices starts at one, so the singleton is charged even at C = 0. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StartSeries
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
variable {n k j : ℕ} {C D L : ℝ}
set_option synthInstance.maxSize 8192

def step (k : ℕ) (a : ℝ) (j : ℕ) := ((j:ℝ)+1)^(2*k)*a^j
def series (k : ℕ) (a : ℝ) := ∑' j : ℕ, step k a j
def factor (k : ℕ) := 2^k + 8^k*Real.exp 1

lemma factor_pos (k : ℕ) : 0 < factor k := by unfold factor; positivity

lemma step_nn (hd : 0 ≤ D) (k j : ℕ) : 0 ≤ step k D j := by unfold step; positivity

lemma ratio (hd : 0 ≤ D) (hr : 4^k*D ≤ 1/2) (j : ℕ) : step k D j ≤ (1/2:ℝ)^j := by
  have a : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hr j)
  rw [step,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) a (2*k)).trans (le_of_eq ?_)
  rw [←pow_mul,mul_comm j,pow_mul,pow_mul]
  norm_num

lemma converges (hd : 0 ≤ D) (hr : 4^k*D ≤ 1/2) : Summable (step k D) :=
  Summable.of_nonneg_of_le (step_nn hd k) (ratio hd hr)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem bounds (hd : 0 ≤ D) (hr : 4^k*D ≤ 1/2) :
    1 ≤ series k D ∧ series k D ≤ 2 := by
  have t := converges hd hr
  have e := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  constructor
  · simpa [step,series] using t.le_tsum 0 (fun i _ => step_nn hd k i)
  exact (t.tsum_le_tsum (ratio hd hr) e.summable).trans (by rw [e.tsum_eq]; norm_num)

end
end CoulombR12.StartSeries
