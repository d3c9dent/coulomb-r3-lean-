import CoulombR3.Section4.UnitsRow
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


/-- Rates, empirical and energy bounds, and total variation, after changing
units. The row and force bounds hold on the very same measurable event. -/
def Full (F : Evolution T) (η : ℝ) :=
  ∃ c C d K : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧ 0 < K ∧
    F.TotalVariation η C d ∧ ∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
      1-C*(n:ℝ)^(-d) ≤ (F.ensemble n).real E ∧ ∀ x ∈ E, Strong F x η c C K

theorem scale_full (G : Solution a T) (v : (ofSolution G).Valid P)
    (h : Clock b T S) (l : ε < η) (p : Simultaneous G.extended G.joint ε) :
    Full (frame (ofSolution G) h) η := by
  obtain ⟨K,r₀,c,C,d,Kp,_,cp,Cp,dp,s,tv⟩ := p
  obtain ⟨D,_,r⟩ := Energy.finite_prefix (eventually_large b l) dp
  let L := max C (max D (stretch b*C))
  have cl : C ≤ L := le_max_left ..
  have dl : D ≤ L := le_max_of_le_right (le_max_left ..)
  have sl : stretch b*C ≤ L := le_max_of_le_right (le_max_right ..)
  have a := lower_pos h.pos cp
  have u := Cp.trans_le cl
  have bp := h.pos
  refine ⟨lower b c,L,d,2*L+b*K+(lower b c)⁻¹,a,u,dp,by positivity,
    tv_rate v h tv Cp.le cl l.le,?_⟩
  intro n np
  rcases r n np with g|e
  · obtain ⟨E,m,f,w⟩ := s n np
    have j := pull_array v h n
    refine ⟨_,j.measurable m,?_,?_⟩
    · rw [j.measureReal_preimage m.nullMeasurableSet]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right cl (by positivity)) 1).trans f
    · intro y hy
      obtain ⟨row₀,p₀⟩ := w (array b⁻¹ n y) hy
      have t := good v h _ p₀ g sl
      have a₁ := row_up G.extended G.joint h row₀ t a np
      have a₂ := strong_average G.extended G.joint h row₀ g
      rw [← array_undo h.pos y]
      exact ⟨t,a₁,a₂⟩
  · refine ⟨∅,MeasurableSet.empty,?_,fun _ a => a.elim⟩
    rw [measureReal_empty]
    exact sub_nonpos.mpr (e.trans (mul_le_mul_of_nonneg_right dl (by positivity)))

theorem from_normalized (P : ClassicalDensity T) (h : Clock b T S)
    (eq : Q.f = scaled b P.f) (ht : T ≤ 1)
    (adm : (∫ t in Icc 0 T, t * P.D₀ t) < 1/16) :
    ∃ F : Evolution S, F.Valid Q ∧
      ∀ η : ℝ, 0 < η → η < 1/12 → Full F η ∧ F.Outcome η := by
  obtain ⟨a,ap,at₀,w⟩ := eventually_budget P h.start adm
  obtain ⟨G,_,_,v,t⟩ := normalized P ap at₀ ht w
  refine ⟨frame (ofSolution G) h,frame_valid v h eq,?_⟩
  intro η ep es
  have l := half_lt_self ep
  obtain ⟨j,o⟩ := t _ (half_pos ep) (l.trans es)
  exact ⟨scale_full G v h l j,outcome v h (fun np => of_solution_regular G np) l o⟩

end
end CoulombR3.Section4.Units
