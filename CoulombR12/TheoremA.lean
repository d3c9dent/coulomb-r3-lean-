import CoulombR12.Statement.Zero

/-! Theorem A (R12, thm:main). The classical solution is supplied through its
first derivatives. Its two-time flow, and hence the initial preimages and the
positions in the return integral, are computed from that same solution.
The event in RatesOn includes the pointwise and supremum energy estimates.
The auxiliary regularity bounds, graph estimates, time normalization and
negative-time extension are absent from this statement. -/

open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit probability_of_mass)
namespace CoulombR12
noncomputable section
open Statement
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

/-- Weighted returns imply the mean-field conclusions on each finite
classical interval. The global particle solution requires no weights.
The marginal order k is unrelated to the local exponent in (W). -/
theorem theorem_A (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ Q : Tower.First T, Q.f 0 = f₀ →
      (∃ θ Γ : PhasePoint → ℝ, LocallyLipschitz θ ∧ LocallyLipschitz Γ ∧
        (∀ z, 0 ≤ θ z ∧ θ z ≤ Γ z ∧ Γ z ≤ 1) ∧
        M f₀ θ ∧ E T (phase Q) θ Γ ∧ W T (phase Q) Γ) →
      ∃ hc : Continuous (uncurry (coupledFlow Q)),
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ Q.f (coupledFlow Q) T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ Q.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hc T k) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  have a := mean_field_limit f₀ compact regular nonnegative mass
  refine ⟨a.1,?_⟩
  intro T tn Q e h
  obtain ⟨P,r⟩ := C11.realize I Q e tn
  have hc := coupled_cont Q P r tn
  refine ⟨hc,?_⟩
  rcases tn.eq_or_lt with he|tp
  · subst T
    exact Statement.singleton I Q e hc
  have w := (conditions_iff regular.1.continuous Q P r).mp h
  obtain ⟨Φ,hΦ,dyn,rates,moments,paths⟩ :=
    a.2 T tp P ((congrFun r 0).trans e) w
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : Φ t = coupledFlow Q t :=
    (coupled_phase Q r dyn t ht).trans (coupled_eq Q ht).symm
  rw [r] at rates moments
  exact ⟨fun ε ep es => rates_congr eq (rates ε ep es),moments,
    fun k kp => paths_congr eq hΦ hc (paths k kp)⟩

end
end CoulombR12
