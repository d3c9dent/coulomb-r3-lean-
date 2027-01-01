import CoulombR12.TwoObserved.Low
import CoulombR12.MeasuredChord.Center

/-! Agreement of the physical comparison pair and both free subtrees with the triangular substitution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoObserved
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}

/-- The auxiliary background in the volume-preserving map supplies
only the interval. Both recursions use the physical field of F. -/
lemma plant_eq {V : Type} [Fintype V] [DecidableEq V] {D : SimpleGraph V}
    (g : Frame D I) (F : FlowData a σ) (X : ℝ → Anchor.Pair)
    (p : I → RoughPin) (i : V) :
    g.plantOnInterval F.extended F.field X p i =
      g.plant (Monitor.clock F) F.field X p i := by
  rw [Frame.plantOnInterval,Frame.plant]
  by_cases e : g.free i
  · simp only [dite_eq_left e]
    rw [plant_eq g F X p (g.pred i)]
    rfl
  simp only [dite_eq_right e]
termination_by D.dist g.left i
decreasing_by
  have d := far_pos g.layout.tree e.1
  rw [Frame.pred, first_stem d]
  exact Nat.lt_of_succ_le (treeParent_spec ..).2.le

lemma walk_eq {V : Type} [Fintype V] [DecidableEq V] {D : SimpleGraph V}
    (g : Frame D I) (F : FlowData a σ) (X : ℝ → Anchor.Pair)
    (p : I → RoughPin) (i : V) (t : ℝ) :
    g.walkOnInterval F.extended F.field X p i t =
      g.walk (Monitor.clock F) F.field X p i t := by
  rw [Frame.walkOnInterval,Frame.walk,plant_eq]
  rfl

def scene (F : FlowData a σ) (cal : Calibration F.base)
    (Y : ℝ) (g : Mount r) (j : RoughPin) (x : PhasePoint) :=
  viewed F n (AnchorFlight.cap (B:=F.extended) cal Y) (PinMoment.pin j.1)
    (g.fast j x) g.left g.right

def planted (F : FlowData a σ) (cal : Calibration F.base)
    (Y : ℝ) (g : Mount r) (j : RoughPin) (x : PhasePoint)
    (p : Others g.slot → RoughPin) :=
  TwoLayout.plant F n (AnchorFlight.cap (B:=F.extended) cal Y) (PinMoment.pin j.1)
    (g.fast j x) g.toFrame j p

lemma seen (g : Mount r) (j : RoughPin) (x : PhasePoint)
    (p : Others g.slot → RoughPin) (i : r.J.verts) (t : ℝ) :
    (scene F cal Y g j x).lines (planted F cal Y g j x p) i t =
      g.walkOnInterval F.extended F.field
        (AnchorFlight.motion g.toFrame (B:=F.extended) cal Y n (merge g.slot j p) x)
        (merge g.slot j p) i t := by
  rw [walk_eq]
  unfold AnchorFlight.motion AnchorFlight.date
  rw [merge_same]
  rfl

end
end CoulombR12.TwoObserved
