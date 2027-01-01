import CoulombR3.Section1.ProbeProof

/-! Smooth radial Coulomb cutoff on the unit scale. The physical field is unchanged outside the ball. -/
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

def profile (x : R3) := Real.smoothTransition ((4*‖x‖^2-1)/3)
def unitForce (x : R3) := profile x • coulombK x

lemma inside (hx : ‖x‖ ≤ 1/2) : unitForce x = 0 := by
  have e : (4*‖x‖^2-1)/3 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [unitForce,profile,Real.smoothTransition.zero_of_nonpos e,zero_smul]

lemma outside (hx : 1 ≤ ‖x‖) : unitForce x = coulombK x := by
  have e : 1 ≤ (4*‖x‖^2-1)/3 := by nlinarith
  rw [unitForce,profile,Real.smoothTransition.one_of_one_le e,one_smul]

lemma bound (x : R3) : ‖unitForce x‖ ≤ 4 := by
  rcases le_total ‖x‖ (1/2) with h|h
  · rw [inside h,norm_zero];norm_num
  rw [unitForce,norm_smul,profile,Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _),norm_coulombK]
  refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by nlinarith : 0 < ‖x‖^2)]
  nlinarith

lemma unit_smooth : ContDiff ℝ ∞ unitForce := by
  have h : ContDiff ℝ ∞ profile := by
    unfold profile
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_id.norm_sq (𝕜:=ℝ))).sub contDiff_const).div_const _)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c:=(0:R3))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:R3) (show (0:ℝ)<1/2 by norm_num)] with y hy
    exact inside (by simpa [Metric.mem_ball] using (show dist y 0 ≤ (1:ℝ)/2 from le_of_lt hy))
  exact h.contDiffAt.smul ((((contDiffAt_id.norm ℝ hx).pow 3).inv
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))).smul contDiffAt_id)

end
end CoulombR12.ClampedField
