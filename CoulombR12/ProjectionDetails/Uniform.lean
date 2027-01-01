import CoulombR12.ProjectionDetails.Stamped

/-! Uniform single-factor and product costs, with the record exponent bounded by 5R. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ProjectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
set_option synthInstance.maxSize 8192

def cost (R : ℕ) : ℝ := ((2*R+1 : ℕ) : ℝ) *
  (Real.exp 1 * ((5*R).factorial : ℝ) * ((3*R : ℕ) : ℝ)^(5*R))

theorem uniform {R p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ 3*R) (hr : r ≤ 2*R)
    {D : ℝ} (hd : 1 ≤ D) :
    let m := r + p
    let C := ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (m.factorial : ℝ) * (p : ℝ)^m) * (2 + D)^m
    1 ≤ C ∧ C ≤ cost R * (2 + D)^(5*R) ∧
      C^(p+1) ≤ cost R ^ (3*R+1) * (2+D)^(5*R*(3*R+1)) := by
  intro m C
  have hm : m ≤ 5*R := by unfold m; omega
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (1 : ℝ) ≤ 2+D := by linarith
  have f : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have e : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have l : 1 ≤ C := by
    unfold C
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ h2)
    refine one_le_mul_of_one_le_of_one_le (by norm_cast; omega) ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le e f) (one_le_pow₀ h1)
  have u : C ≤ cost R * (2+D)^(5*R) := by
    unfold C cost
    have p1 : (p : ℝ) ≤ ((3*R : ℕ) : ℝ) := by exact_mod_cast hpr
    have p2 : (p : ℝ)^m ≤ ((3*R : ℕ) : ℝ)^(5*R) :=
      (pow_le_pow_left₀ (by positivity) p1 m).trans (pow_le_pow_right₀ (h1.trans p1) hm)
    have f1 : (m.factorial : ℝ) ≤ ((5*R).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hm
    have r1 : ((r+1 : ℕ) : ℝ) ≤ ((2*R+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
    have t := pow_le_pow_right₀ h2 hm
    gcongr
  refine ⟨l,u,?_⟩
  rw [pow_mul, ← mul_pow]
  exact (pow_le_pow_right₀ l (Nat.succ_le_succ hpr)).trans (pow_le_pow_left₀ (by linarith) u _)

end
end CoulombR12.ProjectionDetails
