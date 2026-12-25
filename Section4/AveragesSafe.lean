import CoulombR3.Section4.AveragesBounded
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}


open TreeVolume

lemma safe_ae (B : ExtendedBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), x ∈ safe 0 := by
  change ∀ᵐ x ∂samples B (Fin n), ∀ i j, i ≠ j → 0 < ‖diff x i j‖
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases ne : i = j
  · exact Eventually.of_forall fun _ h => (h ne).elim
  have u : ∀ᵐ x ∂samples B (Fin n), 0 < ‖diff x i j‖ := by
    let E := {x : State n | ¬0 < ‖diff x i j‖}
    rw [ae_iff]
    change samples B (Fin n) E = 0
    rw [←measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    let M := pairPositionBound B.toVlasovBackground
    have v : Tendsto (fun r : ℝ => M*r^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => M * r^3) by fun_prop).continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi (0:ℝ)) |>.tendsto
    apply ge_of_tendsto v
    filter_upwards [self_mem_nhdsWithin] with r hr
    have b := initial_position_pair_le _ (trial B n) ne (le_of_lt hr)
    apply le_trans _ b
    exact measureReal_mono fun x hx => (not_lt.mp hx).trans_lt hr
  exact u.mono fun _ e _ => e

lemma global (B : ExtendedBackground) (np : 0 < (n:ℝ)) :
    ∀ᵐ x ∂samples B (Fin n), run x 0 = x ∧ ContinuousOn (run x) (Ici 0) ∧
      ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (run x) (rhs (run x t)) (Ici 0) t ∧
        energy (run x t) = energy x ∧ run x t ∈ safe (radius x) ∧ run x t ∈ safe 0 := by
  filter_upwards [safe_ae B n] with x hx
  obtain ⟨a,b,_,c⟩ := run_spec np hx
  exact ⟨a,b,fun t e => ⟨(c t e).1,(c t e).2.1,(c t e).2.2,safe_run np hx e⟩⟩

end
end CoulombR3.Section4.Averages
