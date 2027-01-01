import CoulombR12.Convergence.Full
import CoulombR12.Classical.Upgrade

/-! Theorem A of Coulomb R12. The kinetic and potential energy errors, the
two-sided Wasserstein estimate, the individual speed and separation bounds
and the label error are all in the single event in `RatesOn`. The total
variation bound uses the same constants, uniformly in the marginal size. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit probability_of_mass)
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable {T S t ε : ℝ} {f₀ : PhasePoint → ℝ}

open Returns

/-- Theorem A. The first assertion is independent of the return hypotheses.
The weights are fixed before ε and before the number of particles. -/
theorem mean_field_limit (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 < T → ∀ P : Density T, P.f 0 = f₀ →
      (∃ W : Weights, massCondition W (phaseDensity f₀) ∧
        elasticCondition W P ∧ returnCondition W P) →
      ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
        Main.Dynamics f₀ P Φ ∧
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  refine ⟨Main.almost_sure_motion I,?_⟩
  rintro T tp P e ⟨W,m,b,h⟩
  obtain ⟨_,Φ,cont,dyn,result⟩ := weighted_of_rates I P e tp W ⟨by rwa [e],b,h⟩
  have q := result (1/24) (by norm_num) (by norm_num)
  exact ⟨Φ,cont,dyn,fun ε ep es => (result ε ep es).rates,q.moments,q.paths⟩

/-- Direct use with any compact classical solution given by its first
derivatives. No sign, mass, second derivative, flow or quantitative
hypothesis about that solution is needed to form the return integrals. -/
theorem mean_field_classical (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1)
    (tp : 0 < T) (Q : Tower.First T) (e : Q.f 0 = f₀) :
    ∃ P : Density T, P.f = Q.f ∧
      ((∃ W : Weights, massCondition W (phaseDensity f₀) ∧
        elasticCondition W P ∧ returnCondition W P) →
      ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
        Main.Dynamics f₀ P Φ ∧
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ Q.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ Q.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k)) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  obtain ⟨P,r⟩ := C11.realize I Q e tp.le
  refine ⟨P,r,fun h => ?_⟩
  rw [← r]
  exact (mean_field_limit f₀ compact regular nonnegative mass).2 T tp P (by rwa [r]) h

end
end CoulombR12
