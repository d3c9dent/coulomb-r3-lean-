import CoulombR12.ScatteringLaw.Average

/-! The given Haar action, its inverse and the change of a jump along its rotated ray. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Rotation (SO haar matrix)
open ScatteringLaw (act average profile axis axis_unit)
variable {r δ η s t C K a N : ℝ} {f : R3 → ℝ≥0∞} {j x : R3}
set_option synthInstance.maxSize 8192

lemma haar_inverse (F : SO → ℝ≥0∞) (m : Measurable F) :
    (∫⁻ g, F g⁻¹ ∂haar) = ∫⁻ g, F g ∂haar := by
  have h (g : SO) : (∫⁻ w, F (g⁻¹*w) ∂haar) = ∫⁻ w, F w ∂haar :=
    (measurePreserving_mul_left haar g⁻¹).lintegral_comp m
  have k (w : SO) : (∫⁻ g, F (g⁻¹*w) ∂haar) = ∫⁻ g, F g⁻¹ ∂haar := by
    simpa only [Function.comp_apply,mul_inv_rev,inv_inv] using (measurePreserving_mul_left haar w⁻¹).lintegral_comp
      (m.comp (show Measurable (fun g : SO => g⁻¹) from continuous_inv.measurable))
  have eq := lintegral_lintegral_swap (μ:=haar) (ν:=haar) (f:=fun g w => F (g⁻¹*w))
    (m.comp (continuous_fst.inv.mul continuous_snd).measurable).aemeasurable
  simp_rw [h,k,lintegral_const,measure_univ,mul_one] at eq
  exact eq.symm

lemma average_eq (m : Measurable f) (x : R3) :
    (∫⁻ g, f (matrix g x) ∂haar) = average f x :=
  (haar_inverse (fun g => f (matrix g x)) (m.comp (Rotation.orbit x))).symm

def enlarge (j : R3) (a : ℝ) (g : SO) := ((‖j‖+a)/‖j‖) • matrix g j

lemma enlarged_m (j : R3) : Measurable (fun p : ℝ × SO => enlarge j p.1 p.2) :=
  ((measurable_const.add measurable_fst).div_const _).smul ((Rotation.orbit j).comp measurable_snd)

lemma displacement (p : 0 < ‖j‖) (h : a ∈ Icc 0 η) (g : SO) :
    dist (enlarge j a g) (matrix g j) = a ∧ dist (enlarge j a g) (matrix g j) ≤ η := by
  have e : ‖matrix g j‖ = ‖j‖ := (Unitary.linearIsometryEquiv g.val).norm_map _
  have e₁ (c : ℝ) (w : R3) : c • w - w = (c-1) • w := by rw [sub_smul, one_smul]
  have d : dist (enlarge j a g) (matrix g j) = a := by
    rw [dist_eq_norm,enlarge,e₁,norm_smul,e,
      show (‖j‖+a)/‖j‖-1 = a/‖j‖ by field_simp;ring,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 p.le),div_mul_cancel₀ _ p.ne']
  exact ⟨d,d.trans_le h.2⟩

lemma spherical (p : 0 < ‖j‖) (an : 0 ≤ a) (m : Measurable f) :
    (∫⁻ g, f (enlarge j a g) ∂haar) = profile f (‖j‖+a) := by
  have v (g : SO) : enlarge j a g = matrix g (((‖j‖+a)/‖j‖) • j) :=
    (map_smul (matrix g) _ _).symm
  simp_rw [v]
  rw [average_eq m]
  apply ScatteringLaw.common m
  rw [norm_smul,axis_unit, Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one,
    norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ p.ne']

end
end CoulombR12.JumpDensity
