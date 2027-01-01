import CoulombR12.ChordSection.Witness

/-! Derive the entry conditions for all three cases directly from the stopped trajectories and the dated pins. -/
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

variable (r₀ : Info obs cal d M ε v η χ k b J₀ J₁)
    (off : Plain a₀ h.slot.val) (cut : a₀.cut = none)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (sz : (internal a₀).card ≤ J₀)
    (acc : Eligible obs cal d M ε k b a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η χ k b h)

include r₀ off in
lemma information (a₁ : Attain obs cal d M ε v η χ k b J₁ h L p p' q g P) :
    SelectedPins.Facts r₀.chk m w cal h χ g P := by
  obtain ⟨x,f,z,t,b,rfl⟩ := a₁
  have s := r₀.motions x
  have tr := obs.first x
  have u := ChordFlight.light r₀.ready t.data r₀.lim
  exact ⟨u.actual.ph,FineGate.fit u.actual s.bd obs.hn,
    ChordFlight.free_at r₀.ready t.data r₀.lim t.sparse.upper t.term r₀.ep,
    s.core,FineGate.permit tr r₀.repr s.facts.groups r₀.chk,
    AnchorPath.family tr s.facts u r₀.room r₀.avail s.bd t.term t.sparse.upper r₀.ep,
    ChordData.readings t.data off t.sparse r₀.len t.dates tr s.start b.2.2 r₀.scale r₀.dp,
    fun _ _ e => ChordData.chord tr t.sparse r₀.reach s.facts.groups e⟩

include r₀ off cut in
lemma together (a₁ : Attain obs cal d M ε v η χ k b J₁ h L p p' q g P)
    (a₂ : Attain obs cal d M ε v η χ k b J₁ h L p p' q g' Q) :
    ChordFlight.Linked h P Q (ChordFlight.fee₀ F w Z k b) χ g g' := by
  obtain ⟨x,f,z,t,b,rfl⟩ := a₁
  obtain ⟨y,f',z',t',b',rfl⟩ := a₂
  exact ChordFlight.linked r₀.ready t.data t'.data r₀.lim off t.sparse.upper t'.sparse.upper cut b b'

include r₀ off cut cyc sz in
theorem integrate {B : (Ed a₀.q → RoughPin) → Prop}
    (live : ∀ g, B g → ∃ P, Attain obs cal d M ε v η χ k b J₁ h L p p' q g P) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0
      (SelectedPins.cost F w A J₀ n) B :=
  SelectedPins.one_chord r₀.ready r₀.len off sz r₀.sizes (fun _ _ => information r₀ off)
    (fun _ _ _ _ => together r₀ off cut) live r₀.one r₀.two L cyc

end
end CoulombR12.ChordSection
