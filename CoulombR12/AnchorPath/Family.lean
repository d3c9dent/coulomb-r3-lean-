import CoulombR12.AnchorPath.Models

/-! Apply the construction to every vertex and orient the separation profile for a triangle. -/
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

structure Family (w : Coordinates.Range) (cal : Calibration B) (h : Anchor.Mount a₀)
    (P : GroupSystem n) (χ : ℝ) : Prop where
  profile : ∃ Y, Pair cal P (code a₀ h.left) (code a₀ h.right) Y
  tracks : ∀ x, Track w cal χ P (code a₀ x)

theorem family (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (facts : Comparison.Facts cal w A P)
    (m : Light F w A χ P)
    (lim : Room w cal χ n)
    (avail : cal.Supply.{0} w.β)
    (bd : Binned.Bound F w A P)
    (gr : Admission.terminal w F.base A β η k (labels hn hc) (graphOf a₀))
    (sp : IntervalRemaining.Upper F A a₀ hn hc (label a₀.q h.slot.val) χ)
    (ll : η ≤ χ) : Family w cal h P χ := by
  have ne : code a₀ h.left ≠ code a₀ h.right := fun x => h.ne (ChordFlight.inj x)
  have z := ChordFlight.isolated tr gr sp ll
  obtain ⟨Y,a⟩ := uniform tr facts m lim avail ne z
  refine ⟨⟨Y,a⟩,fun i => ?_⟩
  by_cases d : i = h.left
  · subst i
    exact tracked_pair (hn:=hn) m bd ne z.1 a
  by_cases c : i = h.right
  · subst i
    exact tracked_pair (hn:=hn) m bd ne.symm z.2 a.flip
  exact tracked (hn:=hn) m bd (ChordFlight.ordinary tr gr sp ll ⟨d,c⟩)

lemma triangle (a : Family w cal h P χ) (g : ChordFlight.Angle h x₀ y₀) :
    ∃ Y, Pair cal P (code a₀ (h.pred x₀)) (code a₀ y₀) Y := by
  obtain ⟨Y,q⟩ := a.profile
  have b := g.2.1
  have c := g.2.2.1
  have ne := g.2.2.2
  unfold Anchor.Frame.free at b c
  push Not at b c
  refine ⟨Y,?_⟩
  by_cases m : h.pred x₀ = h.left
  · rw [m,b (fun v => ne (m.trans v.symm))]
    exact q
  have f : y₀ = h.left := by by_contra v; exact ne ((c m).trans (b v).symm)
  rw [c m,f]
  exact q.flip

end
end CoulombR12.AnchorPath
