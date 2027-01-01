import CoulombR12.OneChord.Traces

/-! At fixed anchor, project histories only after the joint single-pin or double-pin estimate. -/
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


variable {W₀ : (Ed a₀.q → RoughPin) → GroupSystem n → Prop}
    (facts : ∀ g P, W₀ g P → Facts chk m w cal h χ x₀ y₀ g P)
    (links : ∀ g g' P Q, W₀ g P → W₀ g' Q →
      ChordFlight.Linked h P Q (ChordFlight.fee₀ F w Z k b) χ g g')
    (live : ∀ g, B g → ∃ P, W₀ g P)
    (p : Triangle.Affordable F w cal A D₁ n) (r : DoubleLaunch.Affordable F w cal A n)

include r₀ len off sz pn facts links live p r

lemma selected (L : Volume.Shell a₀.q) (e : loose a₀ (x₀,y₀))
    (u : ChordFlight.Select h x₀ y₀) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0 (cost F w A J₀ n) B := by
  rcases u with u | u | u
  · exact SelectedPins.double r₀ len off sz pn live L u.1 u.2.1 (ChordFlight.spoke_adj u.1).ne.symm r
      true _ _ _ _ (fun _ _ f => (facts _ _ f).line u e)
      (common sz pn facts links u.2.2.2 u.2.2.1)
  · exact SelectedPins.double r₀ len off sz pn live L u.1 u.2.1 e.1.ne.symm r
      false _ _ _ _ (fun _ _ f => (facts _ _ f).split u e)
      (common sz pn facts links u.2.2.2 u.2.2.1)
  exact SelectedPins.single r₀ len off sz pn live L u.1 p _ _ _ (fun _ _ f => (facts _ _ f).angle u e)
    (common sz pn facts links (ChordFlight.ends u.2.2.1) (ChordFlight.ends u.2.1))

theorem integrate (L : Volume.Shell a₀.q) (e : loose a₀ (x₀,y₀)) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0 (cost F w A J₀ n) B := by
  rcases ChordFlight.orient h e with v | v
  · exact selected r₀ len off sz pn facts links live p r L e v
  exact selected r₀ len off sz pn (fun _ _ z => (facts _ _ z).rev) links live p r L
    (ChordFlight.reverse e) v

end
end CoulombR12.OneChord
