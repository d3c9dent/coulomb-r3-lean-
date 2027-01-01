import CoulombR12.Radial.Sign

/-! Identification of the enclosed mass with the integral over a ball and the radial and tangential eigenvalues. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open Radial (mass source)
open CoulombR3.Section4.InitialWindow (rho Sphere₂ surface surface_mass)
open Isometries (Invariant)

/-- The flux used in the characteristic equations is precisely the mass
of the spatial ball, including at the degenerate radius zero. -/
lemma ball_mass (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (rn : 0 ≤ r) :
    mass P t r = ∫ x in closedBall (0:R3) r, rho (P.f t) x := by
  let F := (closedBall (0:R3) r).indicator (rho (P.f t))
  have i : Integrable F := (Window.rho_integrable P ht).indicator measurableSet_closedBall
  have e (θ : Sphere₂) : (∫ s in Ioi (0:ℝ), s^2 * F (s • (θ:R3))) =
      ∫ s in (0:ℝ)..r, s^2 * source P t s := by
    have u : Iic r ∩ Ioi (0:ℝ) = Ioc 0 r := by ext; simp [and_comm]
    rw [intervalIntegral.integral_of_le rn,← u,← Measure.restrict_restrict measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have sn : 0 ≤ s := le_of_lt hs
    have m : s • (θ:R3) ∈ closedBall (0:R3) r ↔ s ≤ r := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg sn,mem_sphere_zero_iff_norm.mp θ.property,
        mul_one]
    dsimp only [F]
    by_cases k : s ≤ r
    · rw [indicator_of_mem (m.mpr k),indicator_of_mem (mem_Iic.mpr k)]
      exact congrArg (s^2 * ·) (Isometries.radial h (by simp [norm_smul]))
    rw [indicator_of_notMem (mt m.mp k),indicator_of_notMem (show s ∉ Iic r from k),mul_zero]
  rw [Radial.enclosed ht h rn,← integral_indicator measurableSet_closedBall,Gauss.polar i]
  change _ = ∫ θ : Sphere₂, (∫ s in Ioi (0:ℝ), s^2 * F (s • (θ:R3))) ∂surface
  simp_rw [e]
  rw [integral_const,surface_mass,smul_eq_mul]

theorem gauss_law (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (xp : 0 < ‖x‖) :
    let m := ∫ y in closedBall (0:R3) ‖x‖, rho (P.f t) y
    selfField P.f t x = (m/‖x‖^3) • x ∧
    P.J t x x = (4 * Real.pi * rho (P.f t) x - 2 * (m/‖x‖^3)) • x ∧
    ∀ v : R3, ⟪x,v⟫ = 0 → P.J t x v = (m/‖x‖^3) • v := by
  intro m
  have c : m/‖x‖^3 = Radial.coeff P t ‖x‖ := by
    rw [Radial.coefficient,ball_mass ht h xp.le]
  rw [c]
  refine ⟨Radial.profile h x,Radial.eigen ht h xp,?_⟩
  intro v u
  obtain ⟨D,k⟩ := Radial.jacobian ht h xp
  rw [k,u,mul_zero,zero_smul,add_zero]

end
end CoulombR12.ExampleDetails
