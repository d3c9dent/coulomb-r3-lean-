import CoulombR12.Units.Return
import CoulombR12.Units.Transfer

/-! The precise dependence of Theorem A on (p:rates). The reduction uses the
same product law at time zero, with no intermediate restart. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Units (third divide_clock)
open Returns
variable {T a ε : ℝ}

namespace Rates
/-- In addition to (strong), require all four summands of (truebounds)
on the actual physical system. -/
structure OriginalControl (B : IntervalBackground) (C c ε : ℝ) {n : ℕ} (y : State n)
    : Prop extends Good B C c ε y where
  full : ∃ H : GroupSystem n, IsPhysicalSystem B.toVlasovBackground (trial B n) y B.T H ∧
    ∀ i, bulkTrueBounds H B.T i C

def Proposition (G : FlowData a T) (ε : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ High G.extended (fun _ => OriginalControl G.extended C c ε)

theorem weaken {G : FlowData a T} (h : Proposition G ε) : Input G ε := by
  obtain ⟨C,c,cp,lp,g⟩ := h
  exact ⟨C,c,cp,lp,g.mono (Eventually.of_forall fun _ _ e => e.toGood)⟩

theorem proposition_short (G : FlowData a T) (ep : 0 < ε)
    (budget : ∫ t in Icc 0 T, (t+a)*G.D₀ t ≤ 1/16) : Proposition G ε := by
  let S := (G.positive G.ha G.haT G.hT budget).solution
  obtain ⟨C,c,hC,hc,h⟩ := CoulombR3.Section4.Rates.proposition_4_1_rates S ep
  refine ⟨C,c,hC,hc,?_⟩
  let u : ∀ n : ℕ, State n → Prop := fun _ => CoulombR3.Section4.Rates.Good S.extended C c ε
  have h' : High G.extended u := h
  exact h'.mono (Eventually.of_forall fun _ _ hy =>
    ⟨⟨hy.init,hy.phase,hy.apart,hy.sup,hy.strong⟩,hy.full⟩)

def NormalizedWeighted : Prop :=
  ∀ {T : ℝ} (P : Density T) (tp : 0 < T) (ht : T ≤ 1) (W : Weights),
    Hypotheses W P → ∀ ε : ℝ, 0 < ε → ε < 1/12 →
      Proposition (⟨P,tp,le_rfl,ht⟩ : FlowData T T) ε

end Rates

/-- Transfer the normalized estimate to physical units. The normalized
estimate is proved in `CoulombR12.Convergence.Full`. -/
theorem weighted_of_rates_input (rates : Rates.NormalizedWeighted)
    (I : C11.Datum) (P : Density T) (e : P.f 0 = I.p) (tp : 0 < T)
    (W : Weights) (hw : Hypotheses W P) : Units.Result I P := by
  let a := max 1 T
  have ap : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have h := divide_clock tp ap
  have t : T/a ≤ 1 := (div_le_one ap).mpr (le_max_right ..)
  let Q := Units.rescale P h
  have g := Units.rescale_hypotheses h (Q:=Q) rfl hw
  exact Units.transfer I e h (Q:=Q) rfl t
    ⟨_,h.stop,le_rfl,fun ε ep sm => Rates.weaken (rates Q h.stop t _ g ε ep sm)⟩

end
end CoulombR12
