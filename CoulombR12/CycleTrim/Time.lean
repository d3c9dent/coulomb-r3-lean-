import CoulombR12.CycleTrim.Leaves

/-! Integrate all remaining branch dates and retain any measurable restriction on the circuit times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrim
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion
open Spread (Loop atom atom_m skim skim_m trim roundTrip Layout liftOut)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T C Q : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {K : Set PhasePoint} {c : Loop V}

def expense (a T Q : ℝ) (k : ℕ) :=
  volume (Icc (-a) T) ^ k * ENNReal.ofReal (Q^2 * unitBallVolumeR3^2) ^ k

def tick (a T : ℝ) : ℝ → ℝ≥0∞ := (Icc (-a) T).indicator fun _ => 1

def clock (c : Loop V) (F : FlowData a T) (H : V → Force T)
    (K : Set PhasePoint) (p q : V → ℝ) (G : Set (c.rim → ℝ)) :=
  G.indicator (fun t => ∫⁻ Y, rim c F H K p q t Y)

lemma clock_m {G : Set (c.rim → ℝ)} (m : MeasurableSet K) (g : MeasurableSet G) :
    Measurable (clock c F H K p q G) :=
  ((rim_m m).lintegral_prod_right').indicator g

lemma distribute (c : Loop V) (F : FlowData a T) (H : V → Force T)
    (m : MeasurableSet K) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (cap : ∀ i, q i ≤ Q)
    {G : Set (c.rim → ℝ)} (g : MeasurableSet G)
    (f : (V → ℝ) → (V → PhasePoint) → ℝ≥0∞)
    (sub : ∀ τ P, f τ P ≠ 0 → (∀ i, τ i ∈ Icc (-a) T) ∧ skim c.rim τ ∈ G ∧
      f τ P ≤ restricted F H c.pred c.rim K p q τ P) :
    (∫⁻ τ, ∫⁻ P, f τ P) ≤
      CycleSum.bill c.circ K (CycleIntegral.orbits F (fun i : c.rim => H i))
        (skim c.rim p) (skim c.rim q) G * expense a T Q c.rem := by
  have point (τ : V → ℝ) :
      (∫⁻ P, f τ P) ≤
        (clock c F H K p q G (skim c.rim τ) *
          ∏ i : {i // i ∉ c.rim}, tick a T (τ i.val)) *
            ENNReal.ofReal (Q^2 * unitBallVolumeR3^2) ^ c.rem := by
    by_cases h : ∃ P, f τ P ≠ 0
    · obtain ⟨P,h⟩ := h
      obtain ⟨d,b,_⟩ := sub τ P h
      simp only [tick,indicator_of_mem (d _),Finset.prod_const_one,mul_one,clock,indicator_of_mem b]
      refine le_trans (lintegral_mono ?_) (fixed c F H m pp qp cap τ)
      intro z
      exact (eq_or_ne (f τ z) 0).elim (fun e => e.le.trans bot_le) (fun l => (sub τ z l).2.2)
    push Not at h
    simp [h]
  refine (lintegral_mono point).trans_eq ?_
  rw [lintegral_mul_const' _ _ (by finiteness),trim c.rim _ (fun _ => tick a T) (clock_m m g)
    (fun _ => measurable_const.indicator measurableSet_Icc)]
  have h : ∫⁻ t, tick a T t = volume (Icc (-a) T) := by
    rw [tick,lintegral_indicator_const measurableSet_Icc,one_mul]
  simp only [h,Finset.prod_const,Finset.card_univ,Spread.Loop.rem,clock,expense,mul_assoc]
  rw [lintegral_indicator g]
  rfl

end
end CoulombR12.CycleTrim
