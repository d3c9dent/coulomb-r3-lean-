import CoulombR3.Section4.MeanFieldBudget
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.MeanField
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Background TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : ClassicalDensity T} {G : Background.Solution a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}


open Evolution Picard

/-- Mean-field conclusions at the specified time, with the initial law,
smooth solution and characteristic identified before choosing ε. -/
def Result (I : Initial) (T : ℝ) :=
  ∃ P : ClassicalDensity T, P.f 0 = I.p ∧ Tower.smoothSolution P ∧
    (∀ Q : Tower.First T, Q.f 0 = I.p → ∀ t ∈ Icc 0 T, P.f t = Q.f t) ∧
    ∃ F : Evolution T, F.Valid P ∧ F.f 0 = I.p ∧
      (∀ n, F.ensemble n = copies (phaseDensity I.p) n) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/12 → F.Outcome ε

theorem result_of_evolution (I : Initial) (ht : 0 < T)
    (h : P.f 0 = I.p) {F : Evolution T} (v : F.Valid P)
    (all : ∀ ε : ℝ, 0 < ε → ε < 1/12 → F.Outcome ε) : Result I T := by
  have e := (v.fit 0 ⟨le_rfl,ht.le⟩).trans h
  refine ⟨P,h,Tower.from_data I P ht h,Tower.unique I P ht h,F,v,e,?_,all⟩
  intro n
  rw [ensemble,law,e]

def FiniteInterval (I : Initial) (T : ℝ) :=
  0 < T ∧ ∃ P : ClassicalDensity T, P.f 0 = I.p ∧ Tower.smoothSolution P ∧
    ∀ S : ℝ, 0 < S → ∀ st : S ≤ T,
      ∃ G : Solution S S, G.f = P.f ∧ G.E = selfField P.f ∧
        (ofSolution G).Valid (P.shorten st) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1/12 →
          Simultaneous G.extended G.joint ε ∧ (ofSolution G).Outcome ε

theorem finite_of_budget (I : Initial) (P : ClassicalDensity T)
    (start : P.f 0 = I.p) (tp : 0 < T) (ts : T ≤ 1)
    (budget : (∫ t in Icc 0 T, (t+T)*P.D₀ t) ≤ 1/16) :
    FiniteInterval I T := by
  refine ⟨tp,P,start,Tower.from_data I P tp start,?_⟩
  intro S sp st
  exact normalized (P.shorten st) sp le_rfl (st.trans ts)
    ((shorten_budget P sp.le st sp.le st).trans budget)

theorem FiniteInterval.apply (h : FiniteInterval I T) (sp : 0 < S) (st : S ≤ T) :
    Result I S := by
  obtain ⟨_,P,hp,_,u⟩ := h
  obtain ⟨G,_,_,v,r⟩ := u S sp st
  exact result_of_evolution I sp (P:=P.shorten st) hp v (fun _ e l => (r _ e l).2)

theorem local_interval (I : Initial) : FiniteInterval I I.time :=
  finite_of_budget I I.solution I.solution_initial I.positive I.data.hT I.field_budget

/-- Theorem (thm:main), with the positive Picard interval. -/
theorem mean_field_limit (I : Initial) :
    Global (phaseDensity I.p) ∧
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → Result I T :=
  ⟨global_motion I,I.time,I.positive,fun _ tp st => (local_interval I).apply tp st⟩

end
end CoulombR3.Section4.MeanField
