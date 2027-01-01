import CoulombR12.Fan.Present
import CoulombR12.Route.Rates

/-! A second moment at threshold N^(-α₀) leaves precisely N^α₀ for all logarithmic factors in eq:closeb. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

def target (N : ℝ) := N ^ (-(1/2:ℝ)+α₀)

lemma scaled (n : 0 < N) : N * (N^(-α₀) * target N^2) = N^α₀ := by
  have t : target N ^ 2 = N^((-(1/2:ℝ)+α₀)*2) := by
    rw [Real.rpow_mul n.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast];rfl
  rw [t,←Real.rpow_add n]
  conv_lhs => lhs; rw [←Real.rpow_one N]
  rw [←Real.rpow_add n]
  congr 1
  ring

lemma miss (A C : ℝ) (ap : 0 < A) (cp : 0 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N ≥ M, ∀ w : ℝ, N^(-α₀) ≤ w →
      ¬w*target N^2 ≤ (2+(C+1))*Real.log N^3/(A*N) := by
  have q := Route.absorb (s:=0) (t:=α₀/2) ((2+(C+1))/A) 3
    (by positivity) (half_pos α₀_pos)
  obtain ⟨M,m⟩ := eventually_atTop.1 (q.and (eventually_gt_atTop (1:ℝ)))
  refine ⟨max M 1,le_max_right ..,?_⟩
  intro N n w e b
  obtain ⟨z,p⟩ := m N ((le_max_left _ _).trans n)
  have pn := zero_lt_one.trans p
  rw [Real.rpow_zero,mul_one,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at z
  have u : N^α₀ ≤ N^(α₀/2) := by
    rw [←scaled pn]
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right e (sq_nonneg (target N))).trans b) pn.le).trans
    apply le_trans _ z
    exact le_of_eq (by field_simp)
  exact (Real.rpow_lt_rpow_of_exponent_lt p (half_lt_self α₀_pos)).not_ge u

end
end CoulombR12.ExactScales
