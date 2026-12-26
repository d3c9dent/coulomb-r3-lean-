import CoulombR3.Section4.UnitsDynamics
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


variable {ν₀ : Measure X} {f₀ : X → X → ℝ} {φ ψ : X → X}

lemma square_push {γ : Measure (X × X)} (m : Measurable (uncurry f₀))
    (p : ∀ z w, 0 ≤ f₀ z w) (mφ : Measurable φ)
    (a : ∀ z w, f₀ (φ z) (φ w) ≤ C^2*f₀ z w) (i : Integrable (uncurry f₀) γ) :
    Integrable (fun z => f₀ (φ z.1) (φ z.2)) γ := by
  refine (i.const_mul (C^2)).mono' (m.comp (mφ.prodMap mφ)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (p ..)]
  exact a _ _

lemma cost_push [MeasurableEq X] (μ ν : Measure X) (m : Measurable (uncurry f₀))
    (p : ∀ z w, 0 ≤ f₀ z w) (mφ : Measurable φ) (mψ : Measurable ψ)
    (inv : LeftInverse ψ φ) (cp : 0 < C)
    (a : ∀ z w, f₀ (φ z) (φ w) ≤ C^2*f₀ z w)
    (d : ∀ z w, f₀ (ψ z) (ψ w) ≤ D^2*f₀ z w) :
    infCost f₀ (μ.map φ) (ν.map φ) ≤ C^2 * infCost f₀ μ ν := by
  rcases (costs f₀ (μ.map φ) (ν.map φ)).eq_empty_or_nonempty with e|e
  · rw [infCost,e,Real.sInf_empty]
    exact mul_nonneg (sq_nonneg _) (infCost_nn p _ _)
  have ne : (costs f₀ μ ν).Nonempty := by
    rw [costs_map μ ν mφ mφ mψ mψ inv inv m] at e
    obtain ⟨_,γ,l,i,rfl⟩ := e
    have j : Integrable (uncurry f₀) γ := by
      refine (i.const_mul (D^2)).mono' m.aestronglyMeasurable (Eventually.of_forall ?_)
      intro z
      have v := d (φ z.1) (φ z.2)
      rw [inv _,inv _] at v
      rw [uncurry,Real.norm_of_nonneg (p ..)]
      exact v
    exact ⟨_,γ,l,j,rfl⟩
  rw [mul_comm,← div_le_iff₀ (pow_pos cp 2)]
  apply le_csInf ne
  rintro _ ⟨γ,l,i,rfl⟩
  rw [div_le_iff₀ (pow_pos cp 2),mul_comm _ (C^2)]
  have j := square_push m p mφ a i
  refine (move_cost l mφ mφ m p j).trans ?_
  simpa only [integral_const_mul,uncurry] using
    integral_mono j (i.const_mul (C^2)) (fun z => a z.1 z.2)

lemma distance_push [MeasurableEq X] (μ ν : Measure X) (m : Measurable (uncurry f₀))
    (p : ∀ z w, 0 ≤ f₀ z w) (mφ : Measurable φ) (mψ : Measurable ψ)
    (inv : LeftInverse ψ φ) (cp : 0 < C)
    (a : ∀ z w, f₀ (φ z) (φ w) ≤ C^2*f₀ z w)
    (d : ∀ z w, f₀ (ψ z) (ψ w) ≤ D^2*f₀ z w) :
    Real.sqrt (infCost f₀ (μ.map φ) (ν.map φ)) ≤ C * Real.sqrt (infCost f₀ μ ν) := by
  have v := Real.sqrt_le_sqrt (cost_push μ ν m p mφ mψ inv cp a d)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq cp.le] at v

end
end CoulombR3.Section4.Units
