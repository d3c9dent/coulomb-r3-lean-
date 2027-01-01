import CoulombR12.ChordSection.Borel
import CoulombR12.RepeatCost.Mask

/-! Information retained about each witness throughout the projection of the anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordSection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {p p' : PhasePoint} {q : RoughPin} {f f' g g' : Ed a₀.q → RoughPin}
open FirstEquality (Known fixed_label)
open IntervalRemaining (Sparse)
open Admission (witnesses extract origin Sources Eligible domain)
open Monitor (α₀)
variable (len : a = A.Tbar)

structure Info (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b J₀ : ℕ) (J₁ : Set PhasePoint) : Prop where
  len : a = A.Tbar
  ep : η ≤ χ
  dp : d ≤ 1/100000
  init : ∀ x : X, ∀ i, x.val i ∈ J₁
  motions : ∀ x : X, RepeatCost.Motion F S w cal A (obs.paths x) x.val
  chk : Comparison.Check F S c d₁ D₁ 0 n
  repr : Comparison.Represents F (bulkKStar w.β) D₁ m
  ready : Ready F w cal A Λ d M ε D Z v 2 k b n J₁
  lim : Limit F w cal A Λ d M ε D Z v χ n
  scale : ChordData.Scale F v n
  reach : ChordData.Outreach F A (bulkKStar w.β) n
  room : AnchorPath.Room w cal χ n
  avail : cal.Supply.{0} w.β
  sizes : FineGate.Sizes F w Z χ k b J₀ n
  one : Triangle.Affordable F w cal A D₁ n
  two : DoubleLaunch.Affordable F w cal A n

structure Path (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (h : Anchor.Mount a₀) (L : Volume.Shell a₀.q)
    (x : X) (f : Ed a₀.q → RoughPin) (z : PhasePoint) : Prop where
  data : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode false 0 a₀.F a₀.S
    a₀.turn a₀.origin ∅ L (times f) (points f z) (obs.paths x) obs.hn (obs.hc x)
  term : Admission.terminal w F.base A β η k (labels obs.hn (obs.hc x)) (graphOf a₀)
  sparse : Sparse F A a₀ obs.hn (obs.hc x) (label a₀.q h.slot.val) χ α₀
  dates : ∀ j ∈ internal a₀, j ≠ h.slot.val → ∃ J, Dates.Reading F.base A w
      (labels obs.hn (obs.hc x) (label a₀.q j)) J d M (f j).1

def Attain (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ) (J₁ : Set PhasePoint)
    (h : Anchor.Mount a₀) (L : Volume.Shell a₀.q) (p p' : PhasePoint) (q : RoughPin)
    (g : Ed a₀.q → RoughPin) (P : GroupSystem n) :=
  ∃ (x : X) (f : Ed a₀.q → RoughPin) (z : PhasePoint),
    Path obs cal d M ε v η χ k b J₁ h L x f z ∧
    ChordFlight.PinsAt h v p p' q (obs.paths x) f g ∧ obs.paths x = P

end
end CoulombR12.ChordSection
