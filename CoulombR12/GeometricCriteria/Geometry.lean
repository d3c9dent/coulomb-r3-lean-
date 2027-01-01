import CoulombR12.EndpointDetails.Targets
import CoulombR12.TheoremA

/-! Geometric implications of strict and nonnegative directional forms expressed solely through the prescribed classical solution. -/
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

def Conclusion (f₀ : PhasePoint → ℝ) (Q : Tower.First T) : Prop :=
  ∃ hc : Continuous (uncurry (coupledFlow Q)),
    (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ Q.f (coupledFlow Q) T ε) ∧
    (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ Q.f T p) ∧
    (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hc T k)

def Strict (Q : Tower.First T) : Prop :=
  (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x v : R3, Injective (B Q a b x v)) ∧
  S Q ∧ elastic Q

def EndpointBounds (Q : Tower.First T) : Prop :=
  (∀ d : ℝ, 0 < d → ∃ l : ℝ, 0 < l ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x v w : R3, l * (T-|b-a|) * ‖w‖ ≤ ‖B Q a b x v w‖) ∧
  (∀ R d : ℝ, 0 < d → ∃ l : ℝ, 0 < l ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x v : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → l ≤ ‖B Q a b x v‖) ∧
  (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, b ≠ a → |b-a| < T → ∀ x : R3,
    IsProperMap (X Q a b x) ∧ Bijective (X Q a b x)) ∧
  (∀ R d : ℝ, 0 < R → 0 < d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x y : R3, ‖x‖ ≤ R → ∀ p : ℝ, 0 < p →
      volume.real (target Q a b R p x y) ≤ C * price p (T-|b-a|)) ∧
  (∀ R d : ℝ, 0 < R → 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
    integralW T (phase Q) (fun _ => 1) R d 1 p ≤ C * (p^3*(1+|Real.log p|)))

theorem strict (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 < c Q) : Strict Q := by
  rw [DirichletDetails.constant_eq tn e] at q
  obtain ⟨_,s,t⟩ := strict_directional P q
  refine ⟨?_,(AmbientDetails.shooting_iff e).mpr s,(AmbientDetails.elastic_iff e).mpr t⟩
  intro a ha b hb l x v
  rw [AmbientDetails.block e ha hb]
  exact Variation.strict ha.1 l hb.2 le_rfl q (x,v)

theorem endpoint (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q) : EndpointBounds Q :=
  ⟨fun _ => EndpointDetails.least tn e q,fun R _ => EndpointDetails.largest tn e q R,
    fun _ ha _ hb => EndpointDetails.bijective e q ha hb,
    fun _ _ => EndpointDetails.volume_bound tn e q,fun _ _ => EndpointDetails.average tn e q⟩

end
end CoulombR12.GeometricCriteria
