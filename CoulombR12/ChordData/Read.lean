import CoulombR12.ChordData.Pin

/-! Derive the oriented readings only on the cyclic part of the internal tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordData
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
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (PinsAt mem spoke_name spoke_adj idx_ne)
open IntervalVolume (Plain)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here)
open VelocityTest (lag)
open RepeatPins (orient orient_time)
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {q e : RoughPin} {r D₁ C₁ : ℝ} {I₀ : Full n}

variable {f f' g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times f) (points f z₁) P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times f') (points f' z₂) Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (marks : Plain a₀ h.slot.val)
    (sp : Sparse F A a₀ hn hc (label a₀.q h.slot.val) χ Monitor.α₀)
    (sp' : Sparse F A a₀ hn hc' (label a₀.q h.slot.val) χ Monitor.α₀)
    (len : a = A.Tbar)
    (dates : ∀ j ∈ internal a₀, j ≠ h.slot.val → ∃ J, Dates.Reading F.base A w
      (labels hn hc (label a₀.q j)) J d M (f j).1)
    (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x₁.val)
    (eq : ∀ j ∈ internal a₀, j ≠ h.slot.val → f j = g j)

include a₁ marks in
lemma correct (u : h.free x₀) :
    ‖(signed h x₀ (f (h.idx x₀).val)).2 -
      Restoration.segment P (code a₀ x₀) (code a₀ (h.pred x₀)) (f (h.idx x₀).val).1‖ ≤
        2*boxScaleP0 n v := by
  let j := (h.idx x₀).val
  have a := spoke_name u
  have t : code a₀ x₀ ≠ code a₀ (h.pred x₀) := fun p => (spoke_adj u).ne (ChordFlight.inj p)
  have x : ‖(f j).2 - Restoration.segment P (a₀.turn.child j).val
      (a₀.turn.father j).val (f j).1‖ ≤ 2*boxScaleP0 n v :=
    a₁.error (marks _ (mem _) (idx_ne u)).2
  unfold signed orient
  rcases Sym2.eq_iff.mp ((RepeatPins.names _ j).symm.trans a) with q|q
  · rw [ite_eq_left q.1]
    rwa [q.1,q.2] at x
  have ne := q.1.trans_ne t.symm
  rw [ite_eq_right ne]
  rw [q.1,q.2,TreeVolume.reverse] at x
  change ‖-(f j).2-Restoration.segment P (code a₀ x₀) (code a₀ (h.pred x₀)) (f j).1‖ ≤ _
  rw [sub_neg_eq_add] at x
  rw [sub_eq_add_neg,←neg_add,norm_neg]
  exact x

include a₁ sp dates len in
lemma recorded (u : Cyclic h x₀) : ForceTree.Point F A hn hc (code a₀ x₀)
    (code a₀ (h.pred x₀)) (f (h.idx x₀).val).1 d := by
  have m := mem (h.idx x₀)
  have p := RepeatPins.on_graph m
  have b := sp.present _ p (fun e => idx_ne u.1 (TreeVolume.label_injective _ e)) u.2
  obtain ⟨J,r⟩ := dates _ m (idx_ne u.1)
  rw [spoke_name u.1] at b r
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  exact CoulombR12.Plain.point s.data len
    (fun e => (spoke_adj u.1).ne (ChordFlight.inj e)) b r

include a₁ marks sp dates len tr start₀ eq in
lemma readings (b : Scale F v n) (dp : d ≤ 1/100000) : Reads h P g := by
  intro i u
  rw [←eq _ (mem _) (idx_ne u.1)]
  apply prove_pin b _ _ dp tr start₀
  · unfold signed
    rw [orient_time]
    exact recorded a₁ sp len dates u
  unfold signed
  rw [orient_time]
  exact correct a₁ marks u.1

end
end CoulombR12.ChordData
