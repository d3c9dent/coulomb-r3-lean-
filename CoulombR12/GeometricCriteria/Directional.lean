import CoulombR12.GeometricCriteria.Geometry

/-! Remark rem:D-endpoint for the given solution. Strict positivity gives full velocity rank. Nonnegativity alone yields unit weights and the conclusions of Theorem A. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.GeometricCriteria
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit probability_of_mass)
open Statement Returns
open DirichletDetails (c)
open AmbientDetails (B S elastic)
open EndpointDetails (X price target)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {f₀ : PhasePoint → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

theorem unit (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q)
    (h : Continuous f₀) (init : Q.f 0 = f₀) :
    M f₀ (fun _ => 1) ∧ E T (phase Q) (fun _ => 1) (fun _ => 1) ∧
    W T (phase Q) (fun _ => 1) := by
  rw [DirichletDetails.constant_eq tn e] at q
  have a := Endpoint.unit P tn q
  have m : massCondition unitWeights (phaseDensity f₀) := by
    rw [←init,←e];exact a.mass
  exact ⟨(mass_iff unitWeights h).mp m,(elastic_iff Q P e unitWeights).mp a.elastic,
    (return_iff Q P e unitWeights).mp a.returns⟩

theorem remark_D (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ Q : Tower.First T, Q.f 0 = f₀ →
      (0 < c Q → Strict Q) ∧
      (0 ≤ c Q → EndpointBounds Q ∧
        M f₀ (fun _ => 1) ∧ E T (phase Q) (fun _ => 1) (fun _ => 1) ∧
        W T (phase Q) (fun _ => 1) ∧ Conclusion f₀ Q) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  have a := theorem_A f₀ compact regular nonnegative mass
  refine ⟨a.1,?_⟩
  intro T tn Q eq
  obtain ⟨P,e⟩ := C11.realize I Q eq tn
  refine ⟨strict tn e,fun q => ?_⟩
  obtain ⟨m,l,w⟩ := unit tn e q regular.1.continuous eq
  exact ⟨endpoint tn e q,m,l,w,a.2 T tn Q eq
    ⟨fun _ => 1,fun _ => 1,unitWeights.θ_lip,unitWeights.Γ_lip,
      fun _ => ⟨zero_le_one,le_rfl,le_rfl⟩,m,l,w⟩⟩

end
end CoulombR12.GeometricCriteria
