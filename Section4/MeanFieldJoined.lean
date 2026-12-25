import CoulombR3.Section4.MeanFieldUniform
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


open Evolution

lemma transfer (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Simultaneous B jnt ε)
    (u : ∀ p : ℝ, 1 ≤ p → p < 3 → Energy.Vanishes B (fun _ => Energy.peak B) p)
    (v : ∀ k : ℕ, Marginal.Fixed B k) : (ofBackground B jnt).Outcome ε := by
  obtain ⟨A,l,c,C,d,_,_,cp,Cp,dp,s,tv⟩ := h
  refine ⟨⟨c,C,d,cp,Cp,dp,?_,tv⟩,u,fun k => ⟨(v k).2.2,(v k).1,(v k).2.1⟩⟩
  intro n np
  obtain ⟨E,m,b,w⟩ := s n np
  exact ⟨E,m,b,fun x hx => (w x hx).2⟩

theorem joined (G : Solution a T) (P : ClassicalDensity T) (fit : P.f = G.f)
    (ep : 0 < ε) (small : ε < 1/12) :
    Simultaneous G.extended G.joint ε ∧ (ofSolution G).Outcome ε := by
  obtain ⟨A,l,ap,lp,h⟩ := Rates.proposition_4_1_rates G ep
  have w := Energy.limits_high G ep small ap h
  have m := Marginal.from_rates G P fit ep small h
  have s := simultaneous G.extended G.joint ap lp (h.both w) m.1
  exact ⟨s,transfer G.extended G.joint s
    (fun _ p1 p3 => Energy.peak_vanishes G small w p1 p3) m.2⟩

/-- Every normalized admissible classical interval, with all constants
chosen after the interval and exponent and before the sample sizes. -/
theorem normalized (P : ClassicalDensity T)
    (ha : 0 < a) (hat : a ≤ T) (ht : T ≤ 1)
    (budget : ∫ t in Icc 0 T, (t+a)*P.D₀ t ≤ 1/16) :
    ∃ G : Solution a T, G.f = P.f ∧ G.E = selfField P.f ∧ (ofSolution G).Valid P ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/12 →
      Simultaneous G.extended G.joint ε ∧ (ofSolution G).Outcome ε := by
  let G := (P.positive ha hat ht budget).solution
  exact ⟨G,rfl,rfl,ofSolution_valid G P rfl rfl,fun _ ep sm => joined G P rfl ep sm⟩

end
end CoulombR3.Section4.MeanField
