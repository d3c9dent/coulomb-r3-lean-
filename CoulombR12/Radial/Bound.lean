import CoulombR12.Radial.Exterior

/-! A uniform bound for the full field gradient in terms of the spatial density. -/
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

lemma limited (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rp : 0 < r)
    (g : ∀ x, rho (P.f t) x ≤ C) :
    coeff P t r ≤ 4 * Real.pi * C := by
  have f (s) (hs : s ∈ Icc 0 r) : s^2 * source P t s ≤ r^2 * C :=
    mul_le_mul (pow_le_pow_left₀ hs.1 hs.2 2) (g _) (Window.rho_nn P ht _) (sq_nonneg r)
  have q := intervalIntegral.integral_mono_on (μ:=volume) rp.le ((source_cont P ht).intervalIntegrable _ _)
    intervalIntegrable_const f
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at q
  rw [coefficient,enclosed ht h rp.le,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left q (show 0 ≤ 4 * Real.pi by positivity)).trans_eq (by ring)

lemma bound_aux (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (xp : 0 < ‖x‖)
    (g : ∀ x, rho (P.f t) x ≤ C) (v : R3) :
    ‖P.J t x v‖ ≤ (5*(4*Real.pi*C))*‖v‖ := by
  obtain ⟨D,u,q⟩ := shell ht h xp
  have k := nonneg ht h xp.le
  have m := limited ht h xp g
  have l := mul_le_mul_of_nonneg_left (g x) (show 0 ≤ 4*Real.pi by positivity)
  have n := mul_nonneg (show 0 ≤ 4*Real.pi by positivity) (Window.rho_nn P ht x)
  have i : |D| * ‖x‖^2 ≤ 4 * (4*Real.pi*C) := by
    rw [← abs_of_nonneg (sq_nonneg ‖x‖),← abs_mul,abs_le]
    constructor <;> linarith
  rw [q]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg k,norm_smul,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ 4*Real.pi*C * ‖v‖ + |D| * (‖x‖ * ‖v‖) * ‖x‖ := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = 4*Real.pi*C * ‖v‖ + |D| * ‖x‖^2 * ‖v‖ := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right i (norm_nonneg v)]

theorem bound (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (g : ∀ x, rho (P.f t) x ≤ C) :
    P.D₀ t ≤ 5 * (4 * Real.pi * C) := by
  have cn := (Window.rho_nn P ht 0).trans (g 0)
  rw [P.d_eq t ht]
  apply ciSup_le
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases a : x = 0
  · subst x
    apply sub_nonneg.mp
    exact extend_origin (f:=fun y => 5*(4*Real.pi*C)*‖v‖ - ‖P.J t y v‖)
      (continuousAt_const.sub ((P.dj t ht 0).continuousAt.clm_apply continuousAt_const).norm) v
      (fun _ b _ => sub_nonneg.mpr (bound_aux ht h b g v))
  exact bound_aux ht h (norm_pos_iff.mpr a) g v

end
end CoulombR12.Radial
