import CoulombR12.Radial.Sign

/-! Quantitative negative radial direction outside the projection of the support. -/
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

lemma exterior (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (g : Inside (P.f t) R)
    (xp : 0 < ‖x‖) (le : R < ‖x‖) :
    P.J t x x = (-2 / ‖x‖^3 : ℝ) • x := by
  have i : Inside (P.f t) ‖x‖ := fun z hz => (g z hz).trans le.le
  rw [eigen ht h xp,outside g le,coefficient,full ht h xp.le i]
  congr 1
  ring

theorem negative (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (g : Inside (P.f t) R)
    (rp : 0 < r) (le : R < r) (v : R3) :
    Directional.m P t v ≤ (-2 / r^3) * ‖v‖^2 := by
  by_cases a : v = 0
  · simp [a]
  have u := norm_pos_iff.mpr a
  let k := r/‖v‖
  have kp : 0 < k := div_pos rp u
  have e : ‖k • v‖ = r := by unfold k; rw [norm_smul,Real.norm_of_nonneg kp.le,div_mul_cancel₀ _ u.ne']
  have q := exterior ht h g (show 0 < ‖k • v‖ by rwa [e]) (by rwa [e])
  rw [map_smul,e,smul_comm] at q
  have j := smul_right_injective R3 kp.ne' q
  refine (Directional.at_pos P ht v (k • v)).trans_eq ?_
  rw [form,j,real_inner_smul_right,real_inner_self_eq_norm_sq]

end
end CoulombR12.Radial
