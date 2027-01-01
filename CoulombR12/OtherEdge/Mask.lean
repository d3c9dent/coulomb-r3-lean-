import CoulombR12.OtherEdge.Borel

/-! The admission mask keeps the physical floor on the tested edge, including when it is a bridge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OtherEdge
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
open ChordSection (Info zone Path Attain)
open PairFlight (ReturnsTo)
open FirstEquality (Paths minValue minValue_meas)
open ChordData (sharp)
open CoulombR12.Tree (μ₁)
open ChordFlight (spoke_adj spoke_name)
variable {i₀ j₀ : Fin n} {u₀ : a₀.J.verts}

def Extra (F : FlowData a σ) (A : Graph.Settings) (h : Anchor.Mount a₀)
    (u : a₀.J.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ReturnsTo P (code a₀ u) (code a₀ (h.pred u)) ∧
    (n:ℝ)^(-α₀) ≤ Graph.values F.base A (labels hn hc) (label a₀.q (h.idx u).val)

def mask (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (h : Anchor.Mount a₀) (u : a₀.J.verts) (χ : ℝ) (x : X) :=
  Extra F A h u obs.hn (obs.hc x) ∧ ChordSection.mask obs a₀ h.slot.val χ x

def area (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (d M ε η χ : ℝ) (k b : ℕ) (h : Anchor.Mount a₀) (u : a₀.J.verts) :=
  domain obs d M ε η k b a₀ (mask obs h u χ)

include len in
lemma measurable (h : Anchor.Mount a₀) (u : a₀.J.verts) :
    MeasurableSet (area obs d M ε η χ k b h u) := by
  have s := Draws.book obs len
  have m := RepeatPins.on_graph (mem (h.idx u))
  have hz := fixed_label obs.hn obs.hc (SimpleGraph.not_isDiag_of_mem_edgeSet _
    ((graphOf a₀).edgeSet_subset m))
  refine Admission.domain_known len (Known.both (Known.both
    (known s.read (code a₀ u) (code a₀ (h.pred u))) (Known.le measurable_const
      (s.mass hz))) (ChordSection.known len a₀ h.slot.val χ))

lemma inside (h : Anchor.Mount a₀) (u : a₀.J.verts) :
    area obs d M ε η χ k b h u ⊆ zone obs d M ε η χ k b h :=
  fun _ m => ⟨m.1.2,m.2⟩

def Live (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ) (J₁ : Set PhasePoint)
    (h : Anchor.Mount a₀) (u : a₀.J.verts) (L : Volume.Shell a₀.q) (p p' : PhasePoint) (q : RoughPin)
    (g : Ed a₀.q → RoughPin) (P : GroupSystem n) :=
  ∃ (x : X) (f : Ed a₀.q → RoughPin) (z : PhasePoint),
    Path obs cal d M ε v η χ k b J₁ h L x f z ∧ Extra F A h u obs.hn (obs.hc x) ∧
    ChordFlight.PinsAt h v p p' q (obs.paths x) f g ∧ obs.paths x = P

lemma Live.core (a : Live obs cal d M ε v η χ k b J₁ h u₀ L p p' q g P) :
    Attain obs cal d M ε v η χ k b J₁ h L p p' q g P := by
  obtain ⟨x,f,z,l,_,b,y⟩ := a
  exact ⟨x,f,z,l,b,y⟩

end
end CoulombR12.OtherEdge
