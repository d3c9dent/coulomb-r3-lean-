import CoulombR12.Radial.Shell

/-! The flux is the enclosed mass, with the normalization of the Coulomb kernel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Radial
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
open CoulombR3.Section4.InitialWindow (Sphere₂ surface surface_mass unit_norm)
attribute [local irreducible] Density.J
variable {I : Initial}
set_option synthInstance.maxSize 8192

lemma eigen (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (xp : 0 < ‖x‖) :
    P.J t x x = (4 * Real.pi * rho (P.f t) x - 2 * coeff P t ‖x‖) • x := by
  obtain ⟨D,u,g⟩ := shell ht h xp
  rw [g,real_inner_self_eq_norm_sq,← add_smul,← u]
  congr 1
  ring

lemma radius (rn : 0 ≤ r) : ‖r • axis 0‖ = r := by
  rw [norm_smul,Real.norm_of_nonneg rn,axis_norm,mul_one]

lemma flux (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rp : 0 < r) :
    form (P.J t (r • axis 0)) (axis 0) =
      4 * Real.pi * source P t r - 2 * coeff P t r := by
  have u := eigen ht h (show 0 < ‖r • axis 0‖ by rwa [radius rp.le])
  rw [map_smul,radius rp.le,smul_comm] at u
  have g := smul_right_injective R3 rp.ne' u
  rw [form,g,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm,one_pow,mul_one]
  rfl

lemma mass_deriv (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rp : 0 < r) :
    HasDerivAt (mass P t) (4 * Real.pi * (r^2 * source P t r)) r := by
  have d := ((hasDerivAt_id' r).pow 2).mul (ray P ht r)
  refine d.congr_deriv ?_
  rw [flux ht h rp,coeff]
  norm_num
  field_simp
  ring

lemma source_cont (P : Density T) (ht : t ∈ Icc 0 T) :
    Continuous (fun r => r^2 * source P t r) :=
  (continuous_id.pow 2).mul ((Window.rho_c1 P ht).continuous.comp (continuous_id.smul continuous_const))

lemma enclosed (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rn : 0 ≤ r) :
    mass P t r = 4 * Real.pi * ∫ s in (0:ℝ)..r, s^2 * source P t s := by
  have c : Continuous (mass P t) :=
    (continuous_id.pow 2).mul (continuous_iff_continuousAt.mpr fun s => (ray P ht s).continuousAt)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=mass P t)
    (f':=fun s => 4 * Real.pi * (s^2 * source P t s)) rn c.continuousOn
    (fun _ i => mass_deriv ht h i.1) ((continuous_const.mul (source_cont P ht)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,show mass P t 0 = 0 by simp [mass],sub_zero] at e
  exact e.symm

end
end CoulombR12.Radial
