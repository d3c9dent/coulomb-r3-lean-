import CoulombR3.Section4.EnergyProbability
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma limits_high (G : Background.Solution a T) (ep : 0 < ε) (small : ε < 1/12)
    (cp : 0 < C) (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    High G.extended (fun _ => Limits G.extended ε) :=
  (high_rate G small h).both (energy_rate G h cp ep)

def Bounds (B : ExtendedBackground) (ε c C : ℝ) (x : State n) :=
  ∀ t ∈ Icc 0 B.T,
    c*(n:ℝ)^(-(1/6:ℝ)) ≤ observed B x t ∧
    observed B x t ≤ C * (n:ℝ)^(-(1/6:ℝ)) ∧
    errors B x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

lemma Limits.weaken (h : Limits B ε x) (lc : c ≤ spacing B/2) (uc : upperConst B ≤ C) :
    Bounds B ε c C x := by
  intro t ht
  have w : 0 ≤ (n:ℝ)^(-(1/6:ℝ)) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right lc w).trans (h.1 t ht).1,
    (h.1 t ht).2.trans (mul_le_mul_of_nonneg_right uc w),h.2 t ht⟩

/-- Proposition (p:limits). The event is shared by the two-sided empirical
rate and both energy errors. The Lp limit is for the time supremum of the sum. -/
theorem proposition_4_2_limits (G : Background.Solution a T) (ep : 0 < ε) (small : ε < 1/12) :
    (∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧
      Success G.extended (fun _ => Bounds G.extended ε c C) C d) ∧
    ∀ p : ℝ, 1 ≤ p → p < 3 → Vanishes G.extended (fun _ => peak G.extended) p := by
  obtain ⟨A,l,ap,_,g⟩ := Rates.proposition_4_1_rates G ep
  have h := limits_high G ep small ap g
  refine ⟨?_,fun _ p1 p3 => peak_vanishes G small h p1 p3⟩
  obtain ⟨C,d,cp,dp,s⟩ := success h
  let B := G.extended
  refine ⟨spacing B/2,max C (upperConst B),d,half_pos (spacing_pos B),cp.trans_le
    (le_max_left ..),dp,?_⟩
  intro n np
  obtain ⟨E,m,b,v⟩ := s n np
  refine ⟨E,m,le_trans ?_ b,fun x hx => (v x hx).weaken le_rfl (le_max_right ..)⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) 1

end
end CoulombR3.Section4.Energy
