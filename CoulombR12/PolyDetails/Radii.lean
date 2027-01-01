import CoulombR12.PolyDetails.Near

/-! The contact scale p and velocity scale Q of a split level, with the lower bound uniform down to the shortest positive length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem radii (N K ℓ : ℝ) (np : 0 < N) (kp : 0 < K) (lp : 0 < ℓ) (u : ℓ ≤ 1) :
    let C := 2*K^2
    let p := (C*ℓ^2/N)^(1/3:ℝ)
    let Q := (N*p)^(-(1:ℝ)/2)
    0 < Q ∧ C^(-(1:ℝ)/6)*N^(-(1:ℝ)/3) ≤ Q ∧ N*Q^2*p = 1 ∧
      p/Q = Real.sqrt C * ℓ := by
  intro C p Q
  have cp : 0 < C := by unfold C; positivity
  have pp : 0 < p := by unfold p; positivity
  have pq : 0 < Q := by unfold Q; positivity
  refine ⟨pq,?_,?_,?_⟩
  · have e : Q = N^(-(1:ℝ)/3)*(C*ℓ^2)^(-(1:ℝ)/6) := rpow_Q_eq N K ℓ np
    rw [mul_comm (C^(-(1:ℝ)/6)),e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_of_le_one_right cp.le
      (pow_le_one₀ lp.le u)) (by norm_num)
  · have h : Q^2 = (N*p)⁻¹ := by
      unfold Q
      rw [← Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one,mul_inv,mul_comm]
    rw [h]
    field_simp
  · have e : (p/Q)^2 = C*ℓ^2 := p_div_Q_sq N K ℓ np kp lp
    have h := congrArg Real.sqrt e
    rwa [Real.sqrt_sq (by positivity),Real.sqrt_mul cp.le,Real.sqrt_sq lp.le] at h

end
end CoulombR12.PolyDetails
