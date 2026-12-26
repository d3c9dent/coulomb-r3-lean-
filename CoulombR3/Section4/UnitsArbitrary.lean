import CoulombR3.Section4.UnitsFraction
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


/-- The unnumbered assertion following (admissible). There is no upper
bound on T and the field budget is the unshifted strict inequality. -/
theorem other_time_units (P : ClassicalDensity T) (tp : 0 < T)
    (admissible : (∫ t in Icc 0 T, t*P.D₀ t) < 1/16) :
    ∃ F : Evolution T, F.Valid P ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/12 → Full F ε ∧ F.Outcome ε := by
  let a := max 1 T
  have ap : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have h := divide_clock tp ap
  let Q := rescale P h
  have e : P.f = scaled (third a)⁻¹ Q.f := (scaled_cancel h.pos P.f).symm
  apply from_normalized Q h.inverse e
  · exact (div_le_one ap).mpr (le_max_right ..)
  · exact (clock_budget P h).trans_lt admissible

theorem admissible_interval (I : Initial) (P : ClassicalDensity T)
    (start : P.f 0 = I.p) (tp : 0 < T)
    (admissible : (∫ t in Icc 0 T, t*P.D₀ t) < 1/16) :
    Global (phaseDensity I.p) ∧ Result I T := by
  obtain ⟨_,v,w⟩ := other_time_units P tp admissible
  exact ⟨global_motion I,result_of_evolution I tp start v (fun ε ep es => (w ε ep es).2)⟩

end
end CoulombR3.Section4.Units
