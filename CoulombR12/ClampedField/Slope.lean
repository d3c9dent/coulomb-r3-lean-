import CoulombR12.ClampedField.Shape

/-! Global spatial Lipschitz bound before scaling, including the transition annulus. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

lemma lipschitz_unit :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : R3, ‖unitForce x - unitForce y‖ ≤ C * ‖x-y‖ := by
  have sm : ContDiff ℝ 1 unitForce := unit_smooth.of_le (by simp)
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:R3) 2) sm.locallyLipschitz.locallyLipschitzOn
  refine ⟨M+8,by linarith [M.coe_nonneg],?_⟩
  intro x y
  rcases le_total 1 ‖x-y‖ with h|h
  · have b := mul_le_mul_of_nonneg_left h (show 0 ≤ (M:ℝ)+8 by positivity)
    linarith [norm_sub_le (unitForce x) (unitForce y),bound x,bound y,M.coe_nonneg]
  by_cases g : 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖
  · rw [outside g.1,outside g.2]
    apply (probe_norm_coulombK_sub_le_of_ge (by norm_num) g.1 g.2).trans
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith [M.coe_nonneg]) (norm_nonneg _)
  have l := abs_le.mp ((abs_norm_sub_norm_le x y).trans h)
  have b : ‖x‖ ≤ 2 ∧ ‖y‖ ≤ 2 := by
    push Not at g
    by_cases p : 1 ≤ ‖x‖
    · have := g p; constructor <;> linarith
    constructor <;> linarith
  have t := hM.dist_le_mul (x:=x) (y:=y) (by simpa using b.1) (by simpa using b.2)
  rw [dist_eq_norm,dist_eq_norm] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

def coeff := lipschitz_unit.choose

lemma coeff_one : 1 ≤ coeff := lipschitz_unit.choose_spec.1
lemma coeff_pos : 0 < coeff := zero_lt_one.trans_le coeff_one

lemma coeff_le (x y : R3) : ‖unitForce x - unitForce y‖ ≤ coeff * ‖x-y‖ :=
  lipschitz_unit.choose_spec.2 x y

end
end CoulombR12.ClampedField
