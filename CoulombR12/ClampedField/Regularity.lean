import CoulombR12.ClampedField.Cutoff

/-! Joint regularity at every positive radius, and the exact inactive condition on a physical half core. -/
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

lemma joint : ContDiffOn ℝ ∞ (uncurry cutoff) {w : ℝ × R3 | 0 < w.1} := by
  have d : ContDiffOn ℝ ∞ (fun w : ℝ × R3 => w.1⁻¹) {w | 0 < w.1} :=
    contDiffOn_fst.inv (fun _ e => ne_of_gt e)
  exact ((contDiffOn_fst.pow 2).inv (fun _ e => pow_ne_zero 2 (ne_of_gt e))).smul
    (unit_smooth.comp_contDiffOn (d.smul contDiffOn_snd))

lemma differentiable (d : 0 < D) : ContDiff ℝ ∞ (cutoff D) :=
  joint.comp_contDiff (f:=fun x : R3 => (D,x))
    (contDiff_const.prodMk contDiff_id) (fun _ => d)

lemma derivative (d : 0 < D) (x : R3) : ‖fderiv ℝ (cutoff D) x‖ ≤ coeff/D^3 := by
  let L : ℝ≥0 := ⟨coeff/D^3,div_nonneg coeff_pos.le (by positivity)⟩
  have h : LipschitzWith L (cutoff D) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact slope d y z
  exact norm_fderiv_le_of_lipschitz ℝ h

lemma inactive (d : 0 < D) (l : 2*D ≤ ‖y‖) (e : ‖x-y‖ ≤ ‖y‖ / 2) :
    cutoff D x = coulombK x := by
  apply agrees d
  linarith [(abs_le.mp (abs_norm_sub_norm_le x y)).1]

end
end CoulombR12.ClampedField
