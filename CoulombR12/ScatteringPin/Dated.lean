import CoulombR12.ScatteringLaw.Kernel
import CoulombR12.KeplerVolume.Projection

/-! The true preimage at the pin, the mean-velocity shear and the signed launch at the retained date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open scoped Interval
open DatedPin (Pin)
open KeplerVolume (Sample clock output unshear unshear_vol left shift shift_vol)
open TreeVolume (pre)
open Returns.Chart (assoc unassoc)
open ScatteringLaw (jump kernel)
variable {a T t N H q p R C c A M D : ℝ} {F : FlowData a T}
  {Y : Set Sample} {U : Set Pin} {k : Bool}
attribute [local irreducible] Density.move

def first (F : FlowData a T) (p : ℝ × R3) (z : PhasePoint) :=
  F.toDensity.move (clock T p.1) 0 (z.1,z.2+(-(1/2:ℝ)) • p.2)

def launch (F : FlowData a T) (w : Pin) : Pin := (first F w.2 w.1,w.2)

lemma first_vol (F : FlowData a T) (p : ℝ × R3) :
    MeasurePreserving (first F p) volume volume :=
  (F.toDensity.move_preserves (show clock T p.1 ∈ Icc 0 T from
    ⟨le_min F.origin.2 (le_max_right ..),min_le_left ..⟩) F.origin).comp
    ((MeasurePreserving.id (volume : Measure R3)).prod
      (measurePreserving_add_right volume ((-(1/2:ℝ)) • p.2)))

theorem launch_vol (F : FlowData a T) : MeasurePreserving (launch F) volume volume := by
  have m : Measurable (uncurry (first F)) := by
    unfold uncurry first clock
    exact (F.toDensity.move_cont (by fun_prop) continuous_const (by fun_prop)).measurable
  exact Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (volume : Measure (ℝ × R3))).skew_product (g:=first F)
      m (Eventually.of_forall fun t => (first_vol F t).map_eq)).comp Measure.measurePreserving_swap)

def stage (x : Sample) := left (shift (1/2)) (unshear x)

lemma stage_vol : MeasurePreserving stage volume volume :=
  (shift_vol (1/2)).comp unshear_vol

def event (F : FlowData a T) (N : ℝ) (k : Bool) (x : Sample) :=
  output F x (jump N k (pre x.2).2)

lemma launch_eq (F : FlowData a T) (N : ℝ) (k : Bool) (x : Sample) :
    launch F ((stage x).1,(stage x).2.1,jump N k (stage x).2.2) = event F N k x := rfl

end
end CoulombR12.ScatteringPin
