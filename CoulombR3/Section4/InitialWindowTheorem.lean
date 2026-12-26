import CoulombR3.Section4.InitialWindowBudget
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


/-- Lemma 4.5 (l:window), with both versions of the field budget. -/
theorem lemma_4_5_window (I : Initial) :
    0 < T₀ I ∧ T₀ I ≤ 1/2 ∧
    ∃ P : ClassicalDensity (T₀ I), P.f 0 = I.p ∧ Tower.smoothSolution P ∧
      (∀ t ∈ Icc 0 (T₀ I), Improved I P t ∧
        (∀ x, ‖selfField P.f t x‖ ≤ force I) ∧
        (∀ x, ‖fderiv ℝ (selfField P.f t) x‖ ≤ slope I) ∧ P.D₀ t ≤ slope I) ∧
      (∫ t in Icc 0 (T₀ I), t*P.D₀ t) ≤ 1/128 ∧
      (∫ t in Icc 0 (T₀ I), (t+T₀ I)*P.D₀ t) ≤ 3/128 := by
  obtain ⟨P,hi⟩ := exists_through I
  have p := positive I
  have j := bootstrap P p.le hi le_rfl
  refine ⟨p,half I,P,hi,Tower.from_data I P p hi,?_,
    unshifted_cap P p.le hi le_rfl,shifted_cap P p.le hi le_rfl⟩
  exact fun t ht =>
    ⟨improvement P ht hi ht.2 (fun _ hr => j _ (Icc_subset_Icc_right ht.2 hr)),
      force_bound ht hi (j _ ht),operator_bound ht hi (j _ ht),slope_bound ht hi (j _ ht)⟩

/-- Proposition 4.6 (p:finite). Every subinterval uses a = S, the same
smooth solution restricted in time, and the unconditioned iid law. -/
theorem proposition_4_6_finite (I : Initial) : FiniteInterval I (T₀ I) := by
  obtain ⟨p,u,P,h,_,_,_,b⟩ := lemma_4_5_window I
  exact finite_of_budget I P h p (u.trans (by norm_num)) (b.trans (by norm_num))

/-- Theorem A (thm:main) on the explicit interval (C). -/
theorem theorem_A (I : Initial) :
    Global (phaseDensity I.p) ∧ 0 < T₀ I ∧
      ∀ T : ℝ, 0 < T → T ≤ T₀ I → Result I T :=
  ⟨global_motion I,positive I,fun _ ht st => (proposition_4_6_finite I).apply ht st⟩

/-- Direct version taking just the density and its four initial hypotheses. -/
theorem explicit_mean_field_limit (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (smooth : ContDiff ℝ ∞ f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (probability : IsProbabilityMeasure (phaseDensity f₀)) :
    let initial : Initial := ⟨f₀,compact,smooth,nonnegative,probability⟩
    Global (phaseDensity f₀) ∧ 0 < T₀ initial ∧
      ∀ T : ℝ, 0 < T → T ≤ T₀ initial → Result initial T :=
  theorem_A ⟨f₀,compact,smooth,nonnegative,probability⟩

end
end CoulombR3.Section4.InitialWindow
