import CoulombR12.SelectedPins.Select
import CoulombR12.IntervalCost.Frame

/-! A measurable domain for the one-chord argument. The actual interval hit is needed only at capture. -/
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

def mask (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (a₀ : Specification.Route w H) (j : Ed a₀.q) (χ : ℝ) (x : X) :=
  Sparse F A a₀ obs.hn (obs.hc x) (label a₀.q j) χ α₀

include len in
theorem known (a₀ : Specification.Route w H) (j : Ed a₀.q) (χ : ℝ) :
    Known (mask obs a₀ j χ) := by
  have s := Draws.book obs len
  let D₀ := graphOf a₀
  have p : Known fun x => ∀ i ∈ D₀.edgeSet, i ≠ label a₀.q j →
      Graph.sums F.base A (labels obs.hn (obs.hc x)) (obs.paths x).t₁ i ≤ (n:ℝ)^χ := by
    refine Known.each fun i hi => (Known.const _).imp ?_
    exact Known.le (s.total (fixed_label obs.hn obs.hc (SimpleGraph.not_isDiag_of_mem_edgeSet _
      (D₀.edgeSet_subset hi)))) measurable_const
  have q : Known fun x => ∀ i ∈ D₀.edgeSet, i ≠ label a₀.q j →
      ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x) i) := by
    refine Known.each fun i hi => (Known.const _).imp ?_
    exact (s.mark (fixed_label obs.hn obs.hc (SimpleGraph.not_isDiag_of_mem_edgeSet _
      (D₀.edgeSet_subset hi))) A.ψ).neg
  have r : Known fun x => ∀ i ∈ D₀.edgeSet, i ≠ label a₀.q j → WindowTest.Ring a₀.J i →
      (n:ℝ)^(-α₀) ≤ Graph.values F.base A (labels obs.hn (obs.hc x)) i := by
    refine Known.each fun i hi => (Known.const _).imp ((Known.const _).imp ?_)
    exact Known.le measurable_const (s.mass (fixed_label obs.hn obs.hc
      (SimpleGraph.not_isDiag_of_mem_edgeSet _ (D₀.edgeSet_subset hi))))
  exact (p.both (q.both r)).congr fun _ =>
    ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.small,t.ordinary,t.present⟩⟩

def zone (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (d M ε η χ : ℝ) (k b : ℕ) (h : Anchor.Mount a₀) :=
  domain obs d M ε η k b a₀ (mask obs a₀ h.slot.val χ)

include len in
lemma measurable (h : Anchor.Mount a₀) :
    MeasurableSet (zone obs d M ε η χ k b h) :=
  Admission.domain_known len (known len _ _ _)

end
end CoulombR12.ChordSection
