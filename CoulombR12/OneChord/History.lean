import CoulombR12.OneChord.Restriction
import CoulombR12.ChordSection.Information

/-! The true parent passes the fine test, even though only one specified chord is assumed present. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneChord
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
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v C k b n J₁)
    (len : a = A.Tbar) (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open SimpleGraph
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)


variable {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ x₂ : X} {p p' : PhasePoint} {q : RoughPin} {f f' : Ed a₀.q → RoughPin}
    (info : ChordSection.Info obs cal d M ε v η χ k b J₀ J₁)
open ChordFlight (spoke_name)
open RepeatPins (orient_time)

/-- Local hypotheses for the history under consideration. In particular,
no lower bound is imposed on an edge not in this one fundamental cycle. -/
structure Path (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (h : Anchor.Mount a₀) (x y : a₀.J.verts) (L : Volume.Shell a₀.q)
    (u : X) (f : Ed a₀.q → RoughPin) (z : PhasePoint) : Prop where
  data : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode false 0 a₀.F a₀.S
    a₀.turn a₀.origin ∅ L (times f) (points f z) (obs.paths u) obs.hn (obs.hc u)
  term : Admission.terminal w F.base A β η k (labels obs.hn (obs.hc u)) (graphOf a₀)
  small : IntervalRemaining.Upper F A a₀ obs.hn (obs.hc u) (label a₀.q h.slot.val) χ
  chord : (n:ℝ)^(-Monitor.α₀) ≤
    bulkWeight (obs.paths u) σ A.A (code a₀ x) (code a₀ y)
  point : ∀ i, h.free i → s(i,h.pred i) ∈ (treePath _ a₀.twigs x y).edges →
    ForceTree.Point F A obs.hn (obs.hc u) (code a₀ i)
      (code a₀ (h.pred i)) (f (h.idx i).val).1 d

include info off in
theorem facts (e : loose a₀ (x₀,y₀))
    (t : Path obs cal d M ε v η χ k b J₁ h x₀ y₀ L x₁ f z₁)
    (eq : ∀ j ∈ internal a₀, j ≠ h.slot.val → f j = g j) :
    Facts info.chk m w cal h χ x₀ y₀ g (obs.paths x₁) := by
  have s := info.motions x₁
  have tr := obs.first x₁
  have u := ChordFlight.light info.ready t.data info.lim
  refine ⟨u.actual.ph,FineGate.fit u.actual s.bd obs.hn,
    ChordFlight.free_at info.ready t.data info.lim t.small t.term info.ep,
    s.core,FineGate.permit tr info.repr s.facts.groups info.chk,
    AnchorPath.family tr s.facts u info.room info.avail s.bd t.term t.small info.ep,
    ?_,info.reach tr.orbit s.facts.groups _ _ (fun w => e.1.ne (ChordFlight.inj w)) t.chord⟩
  intro i free sep
  unfold SelectedPins.pin
  rw [←eq _ (mem _) (idx_ne free)]
  apply ChordData.prove_pin info.scale _ _ info.dp tr s.start
  · unfold ChordData.signed
    rw [orient_time]
    exact t.point _ free (edge sep)
  unfold ChordData.signed
  rw [orient_time]
  exact ChordData.correct t.data off free

end
end CoulombR12.OneChord
