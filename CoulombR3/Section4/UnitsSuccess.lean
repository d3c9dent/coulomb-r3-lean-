import CoulombR3.Section4.UnitsEvent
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


theorem rates (v : F.Valid P) (h : Clock b T S) (l : ε < η) (p : F.Outcome ε) :
    ∃ c L d : ℝ, 0 < c ∧ 0 < L ∧ 0 < d ∧
      (frame F h).Success η c L d ∧ (frame F h).TotalVariation η L d := by
  obtain ⟨c,C,d,cp,Cp,dp,s,tv⟩ := p.rates
  obtain ⟨D,_,r⟩ := Energy.finite_prefix (eventually_large b l) dp
  let L := max C (max D (stretch b*C))
  have cl : C ≤ L := le_max_left ..
  have dl : D ≤ L := le_max_of_le_right (le_max_left ..)
  have sl : stretch b*C ≤ L := le_max_of_le_right (le_max_right ..)
  refine ⟨lower b c,L,d,lower_pos h.pos cp,Cp.trans_le cl,dp,?_,tv_rate v h tv Cp.le cl l.le⟩
  intro n np
  rcases r n np with g|e
  · obtain ⟨E,m,a,w⟩ := s n np
    have j := pull_array v h n
    refine ⟨_,j.measurable m,?_,?_⟩
    · rw [j.measureReal_preimage m.nullMeasurableSet]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right cl (by positivity)) 1).trans a
    · intro y hy
      have f := good v h _ (w (array b⁻¹ n y) hy) g sl
      rwa [array_undo h.pos] at f
  · refine ⟨∅,MeasurableSet.empty,?_,fun _ a => a.elim⟩
    rw [measureReal_empty]
    exact sub_nonpos.mpr (e.trans (mul_le_mul_of_nonneg_right dl (by positivity)))

end
end CoulombR3.Section4.Units
