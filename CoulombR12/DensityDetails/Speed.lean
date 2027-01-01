import CoulombR3.Section2.FreePin
import CoulombR12.Passages.Profile

/-! The intermediate logarithmic velocity majorant of the free-pin integral. All pointwise comparisons exclude only the zero-velocity singleton. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open FreePin
variable {N r : ℝ}

def factor (u : ℝ) := 1 + (1+|Real.log u|)^2/u
def integralV (R : ℝ) := ∫⁻ v in FreePin.ball R, ENNReal.ofReal (factor ‖v‖)

lemma velocity (hu : 0 < u) :
    factor u ≤ 5 + 4 * (u^2)⁻¹ := by
  unfold factor
  rcases le_total u 1 with h|h
  · have g := div_le_div_of_nonneg_right (log_cost hu h) hu.le
    rw [show 4*u⁻¹/u = 4*(u^2)⁻¹ by field_simp] at g
    linarith
  · have g := log_cost (inv_pos.mpr hu) (inv_le_one_of_one_le₀ h)
    rw [Real.log_inv, abs_neg,inv_inv] at g
    have b := (div_le_iff₀ hu).mpr g
    linarith [show 0 ≤ (u^2)⁻¹ by positivity]

lemma factor_finite (R : ℝ) : integralV R < ⊤ := by
  have fin : volume (FreePin.ball R) < ⊤ := measure_closedBall_lt_top
  have g : integralV R ≤ ∫⁻ v in FreePin.ball R, (ENNReal.ofReal 5 +
      ENNReal.ofReal 4 * ENNReal.ofReal ((‖v‖^2)⁻¹)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ v : R3 ∂volume, v ≠ 0 by simp [ae_iff])] with v hv
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (velocity (norm_pos_iff.mpr hv))
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
    lintegral_const_mul _ (by fun_prop)] at g
  exact g.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (V_fin R)⟩)

lemma domination (rp : 0 < r) (hu : 0 < u) :
    W N r u ≤ (r^3)⁻¹ * factor u := by
  have qp := q_bounds (N:=N) rp hu.le (le_max_left 1 u) (le_max_right ..)
  rw [W, show (1+|Real.log (q N r u)|)^2/(r^3*q N r u) =
    (r^3)⁻¹*((1+|Real.log (q N r u)|)^2/q N r u) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold factor
  rcases le_total u 1 with h|h
  · have qu : u ≤ q N r u := le_min h (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))])
    have a : |Real.log (q N r u)| ≤ |Real.log u| := by
      rw [abs_of_nonpos (Real.log_nonpos qp.1.le qp.2.1),abs_of_nonpos (Real.log_nonpos hu.le h)]
      exact neg_le_neg (Real.log_le_log hu qu)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    gcongr
  · have e : q N r u = 1 := min_eq_left
      (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))])
    rw [e,Real.log_one, abs_zero,add_zero,one_pow,div_one]
    exact le_add_of_nonneg_right (by positivity)

end
end CoulombR12.DensityDetails
