import CoulombR12.OverlapDetails.Density

/-! Integrate the overlap over time, launch position and terminal position without any boundedness hypothesis on the family of maps. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OverlapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section2.Background
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (R p : ℝ) (M : Measure X) [IsFiniteMeasure M]

def profile (q : X) := ∫ y, amount F R p (q,y) * amount G R p (q,y)

lemma amount_nn (a : X × R3) : 0 ≤ amount F R p a := measureReal_nonneg

lemma profile_nn (q : X) : 0 ≤ profile F G R p q :=
  integral_nonneg fun _ => mul_nonneg (amount_nn ..) (amount_nn ..)

lemma profile_m : Measurable (profile F G R p) :=
  (((amount_m F R p).mul (amount_m G R p)).stronglyMeasurable.integral_prod_right').measurable

theorem bounds (hp : 0 < p) (q : X) :
    fibre (pairs R) (common F G p) q * (p^3*unitBallVolumeR3) ≤ profile F G R p q ∧
    profile F G R p q ≤ fibre (pairs R) (common F G (4*p)) q * doubleVolume p :=
  sandwich (F.atParam q) (G.atParam q) R p hp

lemma profile_integrable (hp : 0 < p) : Integrable (profile F G R p) M := by
  have h := (fibre_fubini (μ:=M) (ν:=pairs R) (common_meas F G (4*p))).1
  exact (h.mul_const (doubleVolume p)).mono_nonneg (profile_m F G R p).aestronglyMeasurable
    (Eventually.of_forall (profile_nn F G R p)) (Eventually.of_forall fun q => (bounds F G R p hp q).2)

theorem product_integrable (hp : 0 < p) :
    Integrable (fun a => amount F R p a * amount G R p a) (M.prod volume) := by
  apply (integrable_prod_iff (f:=fun a => amount F R p a * amount G R p a)
    ((amount_m F R p).mul (amount_m G R p)).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun q => (overlap_integral (F.atParam q) (G.atParam q) R p hp).1,?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (amount_nn ..) (amount_nn ..))]
  exact profile_integrable F G R p M hp

theorem joint (hp : 0 < p) :
    (M.prod (pairs R)).real (common F G p) * (p^3*unitBallVolumeR3) ≤
      (∫ a, amount F R p a * amount G R p a ∂M.prod volume) ∧
    (∫ a, amount F R p a * amount G R p a ∂M.prod volume) ≤
      (M.prod (pairs R)).real (common F G (4*p)) * doubleVolume p := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=M) (ν:=pairs R) (common_meas F G p)
  obtain ⟨j,h⟩ := fibre_fubini (μ:=M) (ν:=pairs R) (common_meas F G (4*p))
  have u := profile_integrable F G R p M hp
  rw [e,h,←integral_mul_const,←integral_mul_const,integral_prod _ (product_integrable F G R p M hp)]
  exact ⟨integral_mono (i.mul_const _) u (fun q => (bounds F G R p hp q).1),
    integral_mono u (j.mul_const _) (fun q => (bounds F G R p hp q).2)⟩

end
end CoulombR12.OverlapDetails
