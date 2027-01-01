import CoulombR12.ChordData.Read
import CoulombR12.ChordData.Outreach
import CoulombR12.Rays.Unmarked

/-! The fixed pair has a calibrated profile by isolation, including when its own weight is small. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorPath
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
open ChordFlight (Light)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here spanR)
open Restoration (single one_cont)
open scoped Interval
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {s₀ t₀ u r D₁ C₁ Y B₁ : ℝ} {I₀ : Full n} {e : LocalEdge P}
    {B : VlasovBackground}

def Room (w : Coordinates.Range) (cal : Calibration B) (χ : ℝ) (n : ℕ) :=
  2*restFee w χ n 1 ≤ cal.tol*(n:ℝ)^(-(1/3:ℝ))

theorem room (w : Coordinates.Range) (cal : Calibration B) (c : χ ≤ 1/10) :
    ∀ᶠ n : ℕ in atTop, Room w cal χ n := by
  filter_upwards [Fan.absorb (2*(1+1+2*(bulkK0 w.β:ℝ))/cal.tol)
    (by linarith only [c] : -(1/2:ℝ)+χ < -(1/3:ℝ))] with n h
  rw [div_mul_eq_mul_div] at h
  rw [Room,restFee,←mul_assoc]
  exact (div_le_iff₀' cal.ep).mp h

def Alone (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (χ : ℝ)
    (P : GroupSystem n) (i j : Fin n) :=
  untouched w B A.A χ P i {j} ∧ untouched w B A.A χ P j {i}

lemma Alone.flip (z : Alone w B A χ P i l) : Alone w B A χ P l i := z.symm

variable (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (facts : Comparison.Facts cal w A P)
    (m : Light F w A χ P)
    (lim : Room w cal χ n)
    (avail : cal.Supply.{0} w.β)

include tr facts m lim avail in
theorem profile (z : Alone w F.base A χ P e.left e.right) : cal.Applies e := by
  refine avail (S:=trial F.extended n) (w:=x₁.val) (s:=P.t₁) (P:=P) tr.orbit facts.groups e ?_
  have lo := Rays.lower tr facts e
  rw [tr.setup.size] at lo
  refine (Individual.signal_le (S:=trial F.extended n) (w:=x₁.val) (s:=P.t₁) tr.orbit e tr.pos.le le_rfl).mpr ?_
  intro t ht s hs
  have ne : e.left ≠ e.right := e.property.1.ne
  have a := Restore.oneward m.actual m.trace (by simpa using ne) z.1 m.beta m.one ht
  have b := Restore.oneward m.actual m.trace (by simpa using ne.symm) z.2 m.beta m.one hs
  rw [Finset.card_singleton,Nat.cast_one] at a b
  exact (add_le_add a b).trans ((two_mul _).symm.trans_le
    (lim.trans (mul_le_mul_of_nonneg_left lo cal.ep.le)))

structure Pair (cal : Calibration B) (P : GroupSystem n) (i j : Fin n) (Q : ℝ) : Prop where
  small : Q ≤ 1
  floor : (n:ℝ)^(-(1/3:ℝ)) ≤ Q
  bound : ∀ t ∈ Icc 0 P.t₁, P.qScale i j t ≤ cal.Cq * Q
  localLaw : Centres.Good cal n P.t₁ Q (P.r i j)

lemma Pair.flip (h : Pair cal P i l Y) : Pair cal P l i Y := by
  refine ⟨h.small,h.floor,fun t a => (congrFun (P.qScale_symm l i) t).trans_le (h.bound t a),?_⟩
  rw [P.r_symm l i]
  exact h.localLaw

include tr facts m lim avail in
theorem uniform (ne : i ≠ l) (z : Alone w F.base A χ P i l) :
    ∃ Y, Pair cal P i l Y := by
  have g (e : LocalEdge P) (b : Alone w F.base A χ P e.left e.right) :
      Pair cal P e.left e.right e.initialScale := by
    have a := profile tr facts m lim avail b
    have lo := Rays.lower tr facts e
    rw [tr.setup.size] at lo
    have law := Centres.good a tr.setup.size
    obtain ⟨p,y,_,_,c,_⟩ := a
    exact ⟨y ▸ p.hQ1,lo,fun t ht => (p.hq t ht).2.trans_eq (by rw [c,y]),law⟩
  rcases lt_or_gt_of_ne ne with d|d
  · let x : LocalEdge P := ⟨(i,l),d,by rw [hc],ne⟩
    exact ⟨_,g x z⟩
  let x : LocalEdge P := ⟨(l,i),d,by rw [hc],ne.symm⟩
  exact ⟨_,(g x z.flip).flip⟩

end
end CoulombR12.AnchorPath
