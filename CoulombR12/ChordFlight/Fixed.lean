import CoulombR12.ChordFlight.Main

/-! Fixing all the pins on a path determines the path within a uniform error on the common prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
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
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}

open IntervalVolume (Plain)
variable {f f' g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times f) (points f z₁) P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times f') (points f' z₂) Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (marks : Plain a₀ h.slot.val)
    (sp : IntervalRemaining.Upper F A a₀ hn hc (label a₀.q h.slot.val) χ)
    (sp' : IntervalRemaining.Upper F A a₀ hn hc' (label a₀.q h.slot.val) χ)
    {p p' : PhasePoint} {q : RoughPin}

include r₀ a₁ a₂ lim sp sp' marks in
theorem linked_sparse (e : PinsAt h v p p' q P f g) (u : PinsAt h v p p' q Q f' g') :
    Linked h P Q (fee₀ F w Z k b) χ g g' := by
  refine ⟨pair r₀ a₁ a₂ lim sp sp' e u,?_⟩
  intro i m v₀
  have j := (e.2.2 _ (mem (h.idx i)) (idx_ne m)).trans
    (v₀.trans (u.2.2 _ (mem (h.idx i)) (idx_ne m)).symm)
  have a := (marks _ (mem (h.idx i)) (idx_ne m)).2
  have name := (restore_name (spoke_name m)).trans (Sym2.eq_swap ..)
  have y := SingleAnchor.fixed a₁.real a₂.real a₁.rel a₂.rel r₀.regular.reg.bar
    a₁.fit (h.idx i).val a name (congrArg Prod.fst j) (congrArg Prod.snd j)
  have n₀ := r₀.limit.n₁
  have u₀ := (SingleAnchor.room_pin n₀ lim.small).trans
    (widen n₀ (by linarith only [lim.vp,lim.small]))
  exact ⟨_,y.1,y.2.1.trans (mul_le_mul_of_nonneg_left u₀ (by norm_num))⟩

include r₀ a₁ lim in
lemma light : Light F w A χ P := by
  obtain ⟨_,_,_,x,_⟩ := a₁.real.pay
  obtain ⟨_,_,_,tr⟩ := x.actual
  exact ⟨VelocityPath.physical tr,lim.ready x,
    (w.hβγ.trans (SingleAnchor.stronger r₀ lim).small).le,r₀.limit.n₁⟩

include r₀ a₁ lim sp in
lemma free_at
    (gr : Admission.terminal w F.base A β η k (labels hn hc) (graphOf a₀))
    (ep : η ≤ χ) : FreeAt F w h χ P := by
  have a := light r₀ a₁ lim
  obtain ⟨_,_,_,x,_⟩ := a₁.real.pay
  obtain ⟨_,_,_,tr⟩ := x.actual
  have c : ∀ {i : a₀.J.verts}, h.free i → untouched w F.base A.A χ P (code a₀ i) ∅ := by
    intro i v
    exact ordinary tr gr sp ep v
  exact ⟨a.actual.stop,fun i m => smooth a (c m)⟩

include r₀ a₁ a₂ lim sp sp' marks in
theorem linked (_cut : a₀.cut = none) (e : PinsAt h v p p' q P f g)
    (u : PinsAt h v p p' q Q f' g') :
    Linked h P Q (fee₀ F w Z k b) χ g g' :=
  linked_sparse r₀ a₁ a₂ lim marks sp sp' e u

end
end CoulombR12.ChordFlight
