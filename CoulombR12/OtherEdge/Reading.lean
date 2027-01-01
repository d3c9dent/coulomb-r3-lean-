import CoulombR12.OtherEdge.Mask

/-! Return to the parent along the oriented tree, using the floor rather than cycle membership. -/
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

variable (r₀ : Info obs cal d M ε v η χ k b J₀ J₁)
    (off : Plain a₀ h.slot.val) (cut : a₀.cut = none)
    (free : h.free u₀)
    (sz : (internal a₀).card ≤ J₀)
    (acc : Eligible obs cal d M ε k b a₀ false u)
    (more : T₁ ⊆ area obs d M ε η χ k b h u₀)

include r₀ off free in
lemma row (a : Live obs cal d M ε v η χ k b J₁ h u₀ L p p' q g P) :
    PairFlight.Row r₀.chk w cal χ m (code a₀ u₀) (code a₀ (h.pred u₀)) P
      (SelectedPins.pin h u₀ g) := by
  have j := ChordSection.information r₀ off a.core
  obtain ⟨x,f,z,t,⟨returns,b⟩,pin,rfl⟩ := a
  refine ⟨j.ph,j.bd,j.free.2 _ free,j.init _,j.gates _ _,j.profile.tracks _,?_,returns⟩
  have m := mem (h.idx u₀)
  have l := idx_ne free
  obtain ⟨J,r⟩ := t.dates _ m l
  rw [spoke_name free] at b r
  obtain ⟨_,_,_,s,_⟩ := t.data.real.pay
  have point := CoulombR12.Plain.point s.data r₀.len
    (fun e => (spoke_adj free).ne (ChordFlight.inj e)) b r
  unfold SelectedPins.pin
  rw [←pin.2.2 _ m l]
  apply ChordData.prove_pin r₀.scale _ _ r₀.dp (obs.first x) (r₀.motions x).start
  · unfold ChordData.signed
    rw [RepeatPins.orient_time]
    exact point
  unfold ChordData.signed
  rw [RepeatPins.orient_time]
  exact ChordData.correct t.data off free

include r₀ off free cut sz in
theorem integrate {B : (Ed a₀.q → RoughPin) → Prop}
    (live : ∀ g, B g → ∃ P, Live obs cal d M ε v η χ k b J₁ h u₀ L p p' q g P) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0
      (SelectedPins.cost F w A J₀ n) B := by
  refine PairFlight.single r₀.ready r₀.len off sz r₀.sizes live L free r₀.one
    (code a₀ u₀) (code a₀ (h.pred u₀)) (fun _ _ => row r₀ off free) ?_
  intro g g' P Q x y same
  have a := ChordSection.information r₀ off x.core
  have b := ChordSection.information r₀ off y.core
  have f := ChordSection.together r₀ off cut x.core y.core
  exact (ChordFlight.compare a.free b.free f (ChordFlight.self_pred free) same sz).mono
    r₀.sizes.shared

end
end CoulombR12.OtherEdge
