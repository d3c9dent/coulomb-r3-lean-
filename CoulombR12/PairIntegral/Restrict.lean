import CoulombR12.PairIntegral.Edge

/-! Measurable time restrictions can be retained while permuting all three integrations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}

abbrev Test := PhasePoint → ℝ → ℝ → Prop

def keep (P : Test) (f : Pair) : Pair :=
  fun y s t => if P y s t then f y s t else 0

def SetBorel (P : Test) :=
  MeasurableSet {w : PhasePoint × ℝ × ℝ | P w.1 w.2.1 w.2.2}

variable {P : Test} {f : Pair}

lemma kept_m (a : SetBorel P) (m : Borel f) : Borel (keep P f) :=
  Measurable.ite a (show Measurable (joint f) from m) measurable_const

lemma kept (h : P y s t) : keep P f y s t = f y s t := ite_eq_left h

lemma lower : keep P f y s t ≤ f y s t := by
  unfold keep
  split
  · exact le_rfl
  exact bot_le

lemma out (h : ¬ P y s t) : keep P f y s t = 0 := ite_eq_right h

def strip (I : Set ℝ) (f : Pair) : Pair := keep (fun _ s _ => s ∈ I) f

lemma strip_m (a : MeasurableSet I) (m : Borel f) : Borel (strip I f) :=
  kept_m (a.preimage measurable_snd.fst) m

lemma strip_cost (a : MeasurableSet I) (m : Borel f) (sub : I ⊆ J) :
    cost J (strip I f) = ∫⁻ s in I, ∫⁻ y, ∫⁻ t in J, f y s t := by
  rw [outer (strip_m a m)]
  have h (s : ℝ) : (∫⁻ y, ∫⁻ t in J, strip I f y s t) =
      I.indicator (fun r => ∫⁻ y, ∫⁻ t in J, f y r t) s := by
    by_cases e : s ∈ I
    · simp only [strip,keep,ite_eq_left e,indicator_of_mem e]
    simp only [strip,keep,ite_eq_right e,lintegral_zero,indicator_of_notMem e]
  simp_rw [h]
  rw [lintegral_indicator a,Measure.restrict_restrict a,inter_eq_left.mpr sub]

lemma reversed_m (m : Borel f) : Borel (fun y s t => f y t s) :=
  m.make measurable_fst measurable_snd.snd measurable_snd.fst

end
end CoulombR12.PairIntegral
