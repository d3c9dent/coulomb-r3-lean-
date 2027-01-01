import CoulombR12.MainTheorem
import CoulombR12.ElasticRank.Condition
import CoulombR12.Endpoint.Unit

/-! Remark (D). Both the strict criterion and the closed endpoint. -/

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


theorem strict_directional (P : Density T) (q : 0 < Directional.constant P T) :
    Secants.Global P ∧ RankTest.S P ∧ ElasticRank.ConditionT P := by
  have g : Secants.Global P := by
    intro a ha b hb h z
    rw [RankTest.rank_injective _ (Variation.strict ha.1 h hb.2 le_rfl q z)]
    decide
  exact ⟨g,fun a ha b hb h z _ => g a ha b hb h z,ElasticRank.global_T P g⟩

/-- Unit weights and the conclusions of Theorem A under c_T ≥ 0. -/
theorem mean_field_directional (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 < T → ∀ P : Density T, P.f 0 = f₀ →
      0 ≤ Directional.constant P T → Hypotheses unitWeights P ∧
      ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
        Main.Dynamics f₀ P Φ ∧
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k) := by
  have a := mean_field_limit f₀ compact regular nonnegative mass
  refine ⟨a.1,?_⟩
  intro T tp P e q
  have h := Endpoint.unit P tp.le q
  exact ⟨h,a.2 T tp P e ⟨unitWeights,by rw [← e]; exact h.mass,h.elastic,h.returns⟩⟩

end
end CoulombR12
