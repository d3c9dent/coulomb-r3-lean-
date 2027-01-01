import CoulombR12.OneChord.Paths

/-! A history is kept for each admitted configuration. Only the designated chord and the ordinary edges on its tree path carry lower bounds. -/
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


structure Facts (chk : Comparison.Check F S c d₁ D₁ 0 n) (m : ℕ) (w : Coordinates.Range)
    (cal : Calibration F.base) (h : Anchor.Mount a₀) (χ : ℝ)
    (x y : a₀.J.verts) (g : Ed a₀.q → RoughPin) (P : GroupSystem n) : Prop where
  ph : Physical P
  bd : FineGate.Fit P σ (TreeVolume.spanR F.base w.β)
  free : ChordFlight.FreeAt F w h χ P
  init : ∀ i, history P 0 i ∈ Initial.inner F S n
  gates : ∀ i j, FineGate.Pass chk m P i j
  profile : AnchorPath.Family w cal h P χ
  reads : ∀ i, h.free i → Separates h x y i →
    ChordData.Pin P (code a₀ i) (code a₀ (h.pred i)) (pin h i g)
  meet : ChordData.Close P (code a₀ x) (code a₀ y)

lemma Facts.rev (f : Facts chk m w cal h χ x₀ y₀ g P) :
    Facts chk m w cal h χ y₀ x₀ g P := by
  refine ⟨f.ph,f.bd,f.free,f.init,f.gates,f.profile,fun i b z => f.reads _ b (flip z),?_⟩
  obtain ⟨t,u,m,w⟩ := f.meet
  exact ⟨t,u,by rwa [P.r_symm],by rwa [P.r_symm, P.qScale_symm]⟩

end
end CoulombR12.OneChord
