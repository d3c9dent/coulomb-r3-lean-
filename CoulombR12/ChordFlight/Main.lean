import CoulombR12.ChordFlight.Compare

/-! A common cost for one measured anchor and for an interacting pair with two initialized phases. -/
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

def fee₀ (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b : ℕ) :=
  max (Restore.finalCost w F.base Z k (buffer w b) 0 4)
    (Restore.finalCost w F.base Z k (buffer w b) 8 4)

def PinsAt (h : Anchor.Mount a₀) (v : ℝ) (p p' : PhasePoint) (q : RoughPin)
    (P : GroupSystem n) (f g : Ed a₀.q → RoughPin) :=
  p ∈ closedBall (history P 0 (a₀.turn.father h.slot.val)) (boxScaleP0 n v) ∧
  (if paired a₀.q h.slot.val then
    p' ∈ closedBall (history P 0 (a₀.turn.child h.slot.val)) (boxScaleP0 n v)
   else f h.slot.val = q) ∧
  ∀ j ∈ internal a₀, j ≠ h.slot.val → f j = g j

lemma main_mem (v : a₀.J.verts) (d : ¬h.free v) :
    v.val ∈ ({a₀.turn.father h.slot.val,a₀.turn.child h.slot.val} : Set H.verts) := by
  have e := (restore_name (root h)).symm.trans (a₀.turn.names h.slot.val)
  unfold Anchor.Frame.free at d
  by_cases l : v = h.left
  · rcases Sym2.eq_iff.mp e with q|q
    · simp [l,q.1]
    simp [l,q.1]
  have r : v = h.right := by by_contra g;exact d ⟨l,g⟩
  rcases Sym2.eq_iff.mp e with q|q
  · simp [r,q.2]
  simp [r,q.2]

include r₀ a₁ a₂ lim sp sp' in
lemma pair (e : PinsAt h v p p' q P f g) (u : PinsAt h v p p' q Q f' g')
    (i : a₀.J.verts) (b₀ : ¬h.free i) :
    Near P Q (code a₀ i) (fee₀ F w Z k b * boxScaleP0 n χ) := by
  have np : 0 ≤ boxScaleP0 n χ := by unfold boxScaleP0; positivity
  have z := e.2.1
  have z' := u.2.1
  by_cases a : paired a₀.q h.slot.val
  · rw [ite_eq_left a] at z z'
    have adj : a₀.q.order.R.Adj (a₀.turn.child h.slot.val) (a₀.turn.father h.slot.val) := by
      unfold paired at a
      rw [a₀.turn.names] at a
      exact a
    have b := SingleAnchor.block r₀ a₁.real a₂.real lim adj.symm e.1 u.1 z z'
    exact (to_near (b _ (main_mem i b₀))).mono (mul_le_mul_of_nonneg_right (le_max_left ..) np)
  rw [ite_eq_right a] at z z'
  have n₀ := (a₀.turn.names h.slot.val).trans (Sym2.eq_swap ..)
  have j := z.trans z'.symm
  have b := SingleAnchor.single r₀ a₁.real a₂.real a₁.rel a₂.rel lim n₀ (mem h.slot) sp sp'
    a (congrArg Prod.fst j) (congrArg Prod.snd j) e.1 u.1
  exact (to_near (b _ (main_mem i b₀))).mono (mul_le_mul_of_nonneg_right (le_max_right ..) np)

end
end CoulombR12.ChordFlight
