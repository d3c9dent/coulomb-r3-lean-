import CoulombR12.ClampedField.Slope

/-! Dependence of the Coulomb majorant and its spatial Lipschitz constant on the arbitrary positive cutoff scale. -/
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

def cutoff (D : ℝ) (x : R3) := (D^2)⁻¹ • unitForce (D⁻¹ • x)

lemma scaled_norm (d : 0 < D) (x : R3) : ‖D⁻¹ • x‖ = ‖x‖/D := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d),inv_mul_eq_div]

lemma vanishes (d : 0 < D) (h : ‖x‖ ≤ D/2) : cutoff D x = 0 := by
  have r : ‖D⁻¹ • x‖ ≤ 1/2 := by
    rw [scaled_norm d,div_le_iff₀ d];linarith
  rw [cutoff,inside r,smul_zero]

lemma agrees (d : 0 < D) (h : D ≤ ‖x‖) : cutoff D x = coulombK x := by
  have r : 1 ≤ ‖D⁻¹ • x‖ := by rw [scaled_norm d];exact (le_div_iff₀ d).2 (by simpa)
  have l : 0 < ‖x‖ := d.trans_le h
  rw [cutoff,outside r,coulombK,coulombK,scaled_norm d,smul_smul,smul_smul]
  congr 1
  field_simp

lemma size (d : 0 < D) (x : R3) : ‖cutoff D x‖ ≤ 4/D^2 := by
  rw [cutoff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (bound _) (by positivity)

lemma slope (d : 0 < D) (x y : R3) :
    ‖cutoff D x - cutoff D y‖ ≤ coeff/D^3 * ‖x-y‖ := by
  rw [cutoff,cutoff,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (coeff_le _ _) (by positivity : 0 ≤ (D^2)⁻¹)).trans_eq ?_
  rw [←smul_sub,scaled_norm d]
  field_simp

end
end CoulombR12.ClampedField
