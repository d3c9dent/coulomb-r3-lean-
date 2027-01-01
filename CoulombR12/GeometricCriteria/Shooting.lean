import CoulombR12.GeometricCriteria.Geometry
import CoulombR12.SupportDetails.Bounds
import CoulombR12.ShootingTheorem

/-! Remark rem:S and the three volume bounds for the supplied solution. The conclusions hold under the two rank conditions, without the weighted hypothesis. -/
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

theorem remark_S (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ Q : Tower.First T, Q.f 0 = f₀ →
      (S Q → ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x u u' : R3,
        (x,u) ∈ tsupport (Q.f a) ∨ (x,u') ∈ tsupport (Q.f a) →
          2 ≤ Shooting.rank (AmbientDetails.J Q a ((x,u,u'),b))) ∧
      (S Q → elastic Q → SupportDetails.Bounds Q ∧ Conclusion f₀ Q) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  have a := mean_field_shooting f₀ compact regular nonnegative mass
  refine ⟨a.1,?_⟩
  intro T tn Q eq
  obtain ⟨P,e⟩ := C11.realize I Q eq tn
  refine ⟨fun h _ ha _ hb lt _ _ _ => AmbientDetails.occupied e h ha hb lt,?_⟩
  intro s t
  have hc := coupled_cont Q P e tn
  refine ⟨SupportDetails.three tn e s t,hc,?_⟩
  rcases tn.eq_or_lt with he|tp
  · subst T
    exact Statement.singleton I Q eq hc
  obtain ⟨Φ,hΦ,dyn,rates,moments,paths⟩ :=
    a.2 T tp P ((congrFun e 0).trans eq) ((AmbientDetails.shooting_iff e).mp s)
      ((AmbientDetails.elastic_iff e).mp t)
  have same (t : ℝ) (ht : t ∈ Icc 0 T) : Φ t = coupledFlow Q t :=
    (coupled_phase Q e dyn t ht).trans (coupled_eq Q ht).symm
  rw [e] at rates moments
  exact ⟨fun ε ep es => rates_congr same (rates ε ep es),moments,
    fun k kp => paths_congr same hΦ hc (paths k kp)⟩

end
end CoulombR12.GeometricCriteria
