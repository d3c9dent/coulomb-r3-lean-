import CoulombR12.Markers.Logarithmic
import CoulombR12.DirectionalTheorem

/-! Example (unit weights beyond the directional criterion). The initial
density is smooth and the position and velocity marginal measures have
trivial Euclidean symmetry. The infimum ranges over all launch states,
with no minimum lag, and the conclusions of Theorem A apply. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit)
namespace CoulombR12
noncomputable section
open Returns
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

theorem negative_example (S : ℝ) (sp : 0 < S) :
    ∃ f₀ : PhasePoint → ℝ, HasCompactSupport f₀ ∧ ContDiff ℝ ∞ f₀ ∧
      (∀ z, 0 ≤ f₀ z) ∧ (∫ z, f₀ z) = 1 ∧ Markers.Asymmetric f₀ ∧
      (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
      ∃ P : Density S, P.f 0 = f₀ ∧ Directional.constant P S < 0 ∧
        0 < IntervalChange.sigma₂ P ∧ Hypotheses unitWeights P ∧
        (∀ R d : ℝ, 0 < d → ∃ C ≥ 0, ∀ r : ℝ, 0 < r →
          weighted unitWeights P R d 1 r ≤ C * (r^3*(1+|Real.log r|))) ∧
        ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
          Main.Dynamics f₀ P Φ ∧
          (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ S ε) ∧
          (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f S p) ∧
          (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ S k) := by
  obtain ⟨I,h,P,e,n,k,g⟩ := Markers.example_negative sp
  have a := mean_field_limit I.p I.compact (Warm.regular I.compact I.smooth) I.nn (Markers.mass I)
  exact ⟨I.p,I.compact,I.smooth,I.nn,Markers.mass I,h,a.1,P,e,n,k,g,Markers.logarithmic P sp.le k,
    a.2 S sp P e ⟨unitWeights,by rw [← e];exact g.mass,g.elastic,g.returns⟩⟩

end
end CoulombR12

