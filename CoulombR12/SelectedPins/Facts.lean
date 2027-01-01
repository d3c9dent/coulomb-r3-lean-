import CoulombR12.SelectedPins.Double

/-! Assemble the actual launch tests and the two shell geometries from cyclic data and a common anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SelectedPins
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

structure Facts (chk : Comparison.Check F S c d₁ D₁ 0 n) (m : ℕ) (w : Coordinates.Range)
    (cal : Calibration F.base) (h : Anchor.Mount a₀) (χ : ℝ)
    (g : Ed a₀.q → RoughPin) (P : GroupSystem n) : Prop where
  ph : Physical P
  bd : FineGate.Fit P σ (TreeVolume.spanR F.base w.β)
  free : ChordFlight.FreeAt F w h χ P
  init : ∀ i, history P 0 i ∈ Initial.inner F S n
  gates : ∀ i j, FineGate.Pass chk m P i j
  profile : AnchorPath.Family w cal h P χ
  reads : ChordData.Reads h P g
  meet : ∀ x y, loose a₀ (x,y) → ChordData.Close P (code a₀ x) (code a₀ y)

variable {W₀ : (Ed a₀.q → RoughPin) → GroupSystem n → Prop}
    (facts : ∀ g P, W₀ g P → Facts chk m w cal h χ g P)
    (links : ∀ g g' P Q, W₀ g P → W₀ g' Q →
      ChordFlight.Linked h P Q (ChordFlight.fee₀ F w Z k b) χ g g')

include pn sz facts links in
lemma common (q : Quiet h U x₀) (r : Quiet h U y₀)
    (g g' : Ed a₀.q → RoughPin) (P Q : GroupSystem n) (f : W₀ g P) (f' : W₀ g' Q)
    (s : Same h U g g') :
    Triangle.common P Q (code a₀ x₀) (code a₀ y₀) :=
  ⟨(ChordFlight.compare (facts _ _ f).free (facts _ _ f').free (links _ _ _ _ f f') q s sz).mono
      pn.shared,
    (ChordFlight.compare (facts _ _ f).free (facts _ _ f').free (links _ _ _ _ f f') r s sz).mono
      pn.shared⟩

lemma Facts.angle (a : Facts chk m w cal h χ g P) (u : ChordFlight.Angle h x₀ y₀)
    (e : loose a₀ (x₀,y₀)) :
    Triangle.Trace chk w cal χ m (code a₀ x₀) (code a₀ (h.pred x₀)) (code a₀ y₀)
      P (pin h x₀ g) :=
  ⟨a.ph,a.bd,a.free.2 _ u.1,a.init _,a.gates _ _,a.profile.tracks _,
    Triangle.strip (AnchorPath.triangle a.profile u),a.reads _ ⟨u.1,u.cycle e⟩,a.meet _ _ e⟩

lemma Facts.line (a : Facts chk m w cal h χ g P) (u : ChordFlight.Line h x₀ y₀)
    (e : loose a₀ (x₀,y₀)) :
    DoubleLaunch.Trace true w cal χ (code a₀ x₀) (code a₀ (h.pred x₀))
      (code a₀ (h.pred (h.pred x₀))) (code a₀ y₀)
      P (pin h (h.pred x₀) g) (pin h x₀ g) :=
  ⟨a.bd,a.free.2 _ u.2.1,a.free.2 _ u.1,a.profile.tracks _,a.profile.tracks _,
    a.reads _ ⟨u.2.1,(u.cycle e).2⟩,a.reads _ ⟨u.1,(u.cycle e).1⟩,a.meet _ _ e⟩

lemma Facts.split (a : Facts chk m w cal h χ g P) (u : ChordFlight.Split h x₀ y₀)
    (e : loose a₀ (x₀,y₀)) :
    DoubleLaunch.Trace false w cal χ (code a₀ x₀) (code a₀ y₀)
      (code a₀ (h.pred y₀)) (code a₀ (h.pred x₀)) P (pin h y₀ g) (pin h x₀ g) :=
  ⟨a.bd,a.free.2 _ u.2.1,a.free.2 _ u.1,a.profile.tracks _,a.profile.tracks _,
    a.reads _ ⟨u.2.1,(u.cycle e).2⟩,a.reads _ ⟨u.1,(u.cycle e).1⟩,a.meet _ _ e⟩

end
end CoulombR12.SelectedPins
