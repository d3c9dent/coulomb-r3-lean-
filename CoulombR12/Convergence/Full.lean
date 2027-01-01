import CoulombR12.Exponents.Fine

/-! R12, Proposition (p:rates) and the weighted mean-field theorem on an
arbitrary finite classical interval. The auxiliary measuring interval is
chosen in the proof. It has no effect on the dynamics or the sampling law. -/

open Set Function MeasureTheory
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

open Returns CoulombR3.Section2.Particles
variable {T a ε : ℝ}

namespace Rates

/-- Only the auxiliary negative interval must be short. Everything asserted
in the rate estimate concerns the original interval and the original labels. -/
theorem proposition_admissible (G : FlowData a T) (W : Weights)
    (hw : Admissible W G.toDensity) (ep : 0 < ε) : Proposition G ε := by
  let b := min T (Local.localTime G.toDensity.M/4)
  have bp : 0 < b := lt_min (G.ha.trans_le G.haT)
    (by positivity [Local.localTime_pos G.toDensity.m_nonneg])
  let F : FlowData b T := ⟨G.toDensity,bp,min_le_left ..,G.hT⟩
  obtain ⟨C,c,cp,lp,high⟩ := Exponents.rates F hw (min_le_right ..) ep
  let u : ∀ n : ℕ, State n → Prop := fun _ => OriginalControl F.extended C c ε
  have h : High G.extended u := high
  refine ⟨C,c,cp,lp,h.mono (Filter.Eventually.of_forall fun _ _ y => ?_)⟩
  exact ⟨⟨y.init,y.phase,y.apart,y.sup,y.strong⟩,y.full⟩

theorem proposition_rates (G : FlowData a T) (W : Weights)
    (hw : Hypotheses W G.toDensity) (ep : 0 < ε) : Proposition G ε :=
  proposition_admissible G W hw.admissible ep

theorem normalizedWeighted : NormalizedWeighted := by
  intro T P tp ht W hw ε ep _
  exact proposition_rates ⟨P,tp,le_rfl,ht⟩ W hw ep

end Rates

/-- The weighted theorem in physical units. No rate, small-field,
short-time or graph estimate is required from the caller. -/
theorem weighted_of_rates
    (I : C11.Datum) (P : Density T) (e : P.f 0 = I.p) (tp : 0 < T)
    (W : Weights) (hw : Hypotheses W P) : Units.Result I P :=
  weighted_of_rates_input Rates.normalizedWeighted I P e tp W hw

end
end CoulombR12
