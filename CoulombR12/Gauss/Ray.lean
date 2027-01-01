import CoulombR12.Gauss.Polar

/-! The radial derivative integrates to the value at the pole. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Gauss
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho Sphere₂ surface surface_mass unit_norm radial_norm)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
set_option synthInstance.maxSize 8192

def kernel (P : Density T) (t : ℝ) (x y : R3) :=
  fderiv ℝ (rho (P.f t)) (x-y) (coulombK y)

lemma ray_eval (P : Density T) (t : ℝ) (x : R3) (θ : Sphere₂) (hr : 0 < r) :
    r^2 * kernel P t x (r • (θ:R3)) =
      fderiv ℝ (rho (P.f t)) (x-r • (θ:R3)) (θ:R3) := by
  rw [kernel,coulombK,radial_norm θ hr.le,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp

theorem ray (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) (θ : Sphere₂) :
    (∫ r in Ioi (0:ℝ), r^2 * kernel P t x (r • (θ:R3))) = rho (P.f t) x := by
  let f (r : ℝ) := rho (P.f t) (x-r • (θ:R3))
  have c := Window.rho_c1 P ht
  have cf : ContDiff ℝ 1 f :=
    c.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (‖x‖+P.c₀))
    intro r hr
    rw [mem_closedBall_zero_iff]
    have k := Window.rho_supp P ht (x:=x-r • (θ:R3)) hr
    have g := norm_sub_le x (x-r • (θ:R3))
    rw [sub_sub_cancel,norm_smul,unit_norm,mul_one] at g
    exact g.trans (add_le_add le_rfl k)
  have e (r) (hr : r ∈ Ioi (0:ℝ)) :
      r^2 * kernel P t x (r • (θ:R3)) = -deriv f r := by
    have d : HasDerivAt (fun s : ℝ => x-s • (θ:R3)) (-(θ:R3)) r := by
      simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const (θ:R3)).const_sub x
    have h := ((c.differentiable (by decide) (x-r • (θ:R3))).hasFDerivAt.comp_hasDerivAt r d)
    change HasDerivAt f _ r at h
    rw [ray_eval P t x θ hr,h.deriv,map_neg,neg_neg]
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_neg,hf.integral_Ioi_deriv_eq cf]
  simp [f]

end
end CoulombR12.Gauss
