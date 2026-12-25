import CoulombR3.Section4.MainDynamics
import CoulombR3.Section4.MainBounds
import CoulombR3.Section4.MainMoments
import CoulombR3.Section4.MainFixed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

/-- The explicit choice (C) only uses the initial density. The gradient
norm is the operator norm in Euclidean phase coordinates. -/
def window (f₀ : PhasePoint → ℝ) : ℝ :=
  let V := sSup ((fun z : PhasePoint => ‖z.2‖) '' tsupport f₀)
  let A := (4*Real.pi/3)*(V+1)^3
  let F := ⨆ z, f₀ z
  let D := ⨆ z, dn (fderiv ℝ f₀ z)
  let M := 1 + 4*Real.pi*A*F
  let H := 2 + 4*Real.pi*A*F + 8*Real.pi*A*D
  min (1/(2*M)) (min (Real.log 2/(2*(1+H))) (1/(8*Real.sqrt H)))

lemma window_eq (I : Initial) : window I.p = T₀ I := rfl

/-- All positive subintervals use one flow. Only the rate constants are
chosen after fixing the endpoint and the exponent. -/
theorem all_intervals (I : Initial) :
    0 < window I.p ∧
    ∃ P : ClassicalDensity (window I.p), ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ hΦ : Continuous (uncurry Φ), Dynamics I.p P Φ ∧
      ∀ T : ℝ, 0 < T → T ≤ window I.p →
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn I.p P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit I.p P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit I.p hΦ T k) := by
  rw [window_eq]
  obtain ⟨pos,P,e,s,u⟩ := proposition_4_6_finite I
  obtain ⟨H,_,_,v,_⟩ := u _ pos le_rfl
  have whole : (ofSolution H).Valid P := v
  refine ⟨pos,P,(ofSolution H).Φ,(ofSolution H).joint,dynamics I whole pos e s,?_⟩
  intro T tp st
  obtain ⟨G,_,_,h,q⟩ := u T tp st
  have agree : ∀ t ∈ Icc 0 T, (ofSolution G).Φ t = (ofSolution H).Φ t :=
    fun _ ht => characteristic_agrees whole st h ht
  have w := (q (1/24) (by norm_num) (by norm_num)).2
  exact ⟨fun ε ep sm => rates h e agree (q ε ep sm).2,
    fun p p1 p3 => moments h e p1 p3 (w.moments p p1 p3),
    fun k kp => fixed_paths h tp.le e (ofSolution H).joint agree kp (w.fixed k)⟩

/-- Mean-field limit (thm:main), equations (A), (B) and (C).
The sole input is a nonnegative smooth compactly supported density of
mass one. The sample is the original iid product. The same two-sided
motion supplies the empirical measures, energies, marginals and paths. -/
theorem _root_.CoulombR3.mean_field_limit (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (smooth : ContDiff ℝ ∞ f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    0 < window f₀ ∧
    ∃ P : ClassicalDensity (window f₀), ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ hΦ : Continuous (uncurry Φ), Dynamics f₀ P Φ ∧
      ∀ T : ℝ, 0 < T → T ≤ window f₀ →
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k) := by
  let I : Initial := ⟨f₀,compact,smooth,nonnegative,probability_of_mass nonnegative mass⟩
  exact ⟨almost_sure_motion I,all_intervals I⟩

end
end CoulombR3.Section4.Main
