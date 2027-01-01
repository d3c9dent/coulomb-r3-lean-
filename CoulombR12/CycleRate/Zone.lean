import CoulombR12.CycleTrim.Sum

/-! Circumference constraints and admissible dates. Negative drift is needed only in the long regime. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion CycleTrim
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleIntegral (amount mult cut inflate toll localFee)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d U S : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}

def short (F : FlowData a T) (C δ : ℝ) := C * δ ≤ Local.localTime F.toDensity.M

def band (a T C δ : ℝ) (τ : V → ℝ) :=
  (∀ i, τ i ∈ Icc (-a) T) ∧ (∀ i j, |τ i - τ j| ≤ C * δ) ∧ ∃ i j, δ ≤ |τ i - τ j|

lemma band_m : MeasurableSet {τ : V → ℝ | band a T C δ τ} := by
  simp only [band,ofPred_and,ofPred_forall,ofPred_exists]
  refine (MeasurableSet.iInter fun _ => (measurableSet_Icc.preimage (measurable_pi_apply _))).inter
    ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le ?_
      measurable_const).inter (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        measurableSet_le measurable_const ?_)) <;> fun_prop

def zone (F : FlowData a T) (C δ : ℝ) (p q : V → ℝ) :=
  {τ | band a T C δ τ ∧ (short F C δ ∨ ∀ i, trueTime (p i) (q i) (τ i))}

lemma zone_m : MeasurableSet (zone F C δ p q) := by
  simp only [zone,ofPred_and,ofPred_or,ofPred_forall]
  exact band_m.inter ((MeasurableSet.const _).union
    (MeasurableSet.iInter fun _ => CycleLong.true_m.preimage (measurable_pi_apply _)))

def window (c : Loop V) (u : V) (F : FlowData a T) (C δ b d : ℝ) :=
  {τ : V → ℝ | τ u ∈ Icc (-a) T ∧ band a T C δ (skim c.rim τ) ∧
    (short F C δ ∨ trueTime b d (τ u))}

lemma window_m : MeasurableSet (window c u F C δ b d) := by
  simp only [window,ofPred_and,ofPred_or]
  exact (measurableSet_Icc.preimage (measurable_pi_apply _)).inter
    ((band_m.preimage (skim_m _)).inter ((MeasurableSet.const _).union
      (CycleLong.true_m.preimage (measurable_pi_apply _))))

structure Input (F : FlowData a T) (C δ R Q η : ℝ) (K : Set PhasePoint) (n : ℕ) : Prop where
  cp : 1 ≤ C
  dp : 0 < δ
  ds : δ ≤ 1
  qp : 1 ≤ Q
  rp : 0 < R
  m : MeasurableSet K
  vol : volume K ≤ ENNReal.ofReal R
  nn : 1 ≤ (n:ℝ)^η
  paid : CycleLong.Price F.toDensity K a (Local.localTime F.toDensity.M) Q 3 η n

structure Fits (N Q b d : ℝ) : Prop where
  low : N^(-3:ℝ) ≤ b
  high : b ≤ Q
  pos : 0 < b
  vel : 0 < d
  cap : d ≤ Q

end
end CoulombR12.CycleRate
