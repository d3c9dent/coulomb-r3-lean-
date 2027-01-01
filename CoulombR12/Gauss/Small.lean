import CoulombR12.Gauss.Decay

/-! Uniform decay in space and the sign of the directional infimum. -/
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

theorem small (P : Density T) (p : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ x : R3, R < ‖x‖ → ‖P.J t x‖ ≤ ε := by
  let r := max 1 (2/ε)
  have h : 1 ≤ r := le_max_left ..
  have e : 2/ε ≤ r := le_max_right ..
  have m : r ≤ r^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n:=2))
      (zero_le_one.trans h)]
  refine ⟨max 1 (P.c₀+r),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro t ht x hx
  apply (decay P ht h ((le_max_right ..).trans_lt hx)).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (by have := zero_lt_one.trans_le h; positivity),mul_comm]
  exact (div_le_iff₀ p).mp (e.trans m)

theorem nonpos (P : Density T) (ht : t ∈ Icc 0 T) (w : R3) :
    Directional.m P t w ≤ 0 := by
  by_contra! p
  let ε := Directional.m P t w / (‖w‖^2+1)
  have e : 0 < ε := div_pos p (by positivity)
  obtain ⟨R,b,k⟩ := small P e
  let y := (R+1) • axis 0
  have h : R < ‖y‖ := by
    rw [show y = _ from rfl,norm_smul,axis_norm,Real.norm_of_nonneg (by positivity),mul_one]
    linarith
  have i := (Directional.at_pos P ht w y).trans
    (abs_le.mp (Directional.form_bound (k t ht y h) w)).2
  have j : ε*(‖w‖^2+1) = Directional.m P t w := div_mul_cancel₀ _ (by positivity)
  linarith only [i,j,e]

end
end CoulombR12.Gauss
