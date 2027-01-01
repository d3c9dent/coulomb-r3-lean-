import CoulombR12.JumpSeat.First

/-! In a block, auxiliary time is an integration variable while the physical launch time is fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run

def afterCore (F : FlowData a T) (s D : ℝ) :=
  group ∘ left (fun _ => F.toDensity.move s 0) ∘ left (shift (-(1/2))) ∘
    right (fun _ => KeplerVolume.drift (-D))

lemma after_vol (F : FlowData a T) (hs : s ∈ Icc 0 T) (D : ℝ) :
    MeasurePreserving (afterCore F s D) volume volume := by
  have m := F.toDensity.move_preserves hs F.origin
  have a : MeasurePreserving (left (fun _ => F.toDensity.move s 0)) volume volume :=
    left_vol (m.measurable.comp measurable_snd) (fun _ => m)
  exact group_vol.comp (a.comp ((shift_vol (-(1/2))).comp
    (return_vol (D:=fun _ => D) measurable_const)))

abbrev Input := ℝ × PhasePoint × PhasePoint

def before (N D : ℝ) (m : ℕ) (x : Input) :=
  right (fun _ => run N D m) (left (shift (1/2)) (x.2.1,x.1,x.2.2))

lemma before_vol (N D : ℝ) (m : ℕ) :
    MeasurePreserving (before N D m) volume volume :=
  (iterate_vol N (D:=fun _ => D) measurable_const m).comp
    ((shift_vol (1/2)).comp (Returns.Chart.switch ℝ PhasePoint PhasePoint))

def Admits (F : FlowData a T) (s N D p : ℝ) (U : Set Pin) (x : Input) :=
  ∃ K : KeplerSolution, K.N = N ∧ s ∈ Icc 0 K.T ∧ s+D ∈ Icc 0 K.T ∧
    state K s = x.2.2 ∧ ‖K.z (s+D)-D • K.v (s+D)‖ ≤ p ∧
    (source F s x.2.1 x.2.2 (K.v (s+D)),x.1,K.v (s+D)) ∈ U

end
end CoulombR12.BlockVolume
