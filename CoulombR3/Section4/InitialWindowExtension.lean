import CoulombR3.Section4.InitialWindowRestart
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


theorem exists_through (I : Initial) :
    ∃ P : ClassicalDensity (T₀ I), P.f 0 = I.p := by
  obtain ⟨δ,dp,step⟩ := Scaled.uniform_classical_restart I.compact I.smooth
    (phaseRadius I) (slope I) (T₀ I)
  have iter (n : ℕ) : ∃ S : ℝ, 0 < S ∧ (T₀ I ≤ S ∨ n*δ ≤ S) ∧
      ∃ P : ClassicalDensity S, P.f 0 = I.p := by
    induction n with
    | zero =>
      exact ⟨I.time,I.positive,Or.inr (by simpa using I.positive.le),I.solution,I.solution_initial⟩
    | succ n ih =>
      obtain ⟨t,tp,h,P,hi⟩ := ih
      by_cases e : T₀ I ≤ t
      · exact ⟨t,tp,Or.inl e,P,hi⟩
      have le := (not_le.mp e).le
      obtain ⟨Q,f⟩ := step P tp.le le hi (phase_cap P tp.le hi le) (accumulated P tp.le hi le)
      refine ⟨t+δ,add_pos tp dp,Or.inr ?_,Q,(f _ ⟨le_rfl,tp.le⟩).trans hi⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_left (h.resolve_left e) _
  obtain ⟨n,hn⟩ := exists_nat_gt (T₀ I/δ)
  obtain ⟨s,_,h,Q,hi⟩ := iter n
  have a : T₀ I ≤ s := h.elim id (fun u => ((div_lt_iff₀ dp).mp hn).le.trans u)
  exact ⟨Q.shorten a,hi⟩

end
end CoulombR3.Section4.InitialWindow
