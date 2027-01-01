import CoulombR12.OneChord.Fixed

/-! A second treatment of the anchor at its own measurement date, including negative pin times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MeasuredChord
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
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open SimpleGraph
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)

open OneChord (join spine others onTree Path)
open AnchorVolume (admits restricted Sections)
open TreeVolume (Config)
open AnchorFlight (Board Setup Peak date motion fee estimate measured board paper_sizes)
open Restoration (R Rp)
open CoulombR12.Tree (μ₀ μ₁)
variable {N Q₀ M₁ Y K : ℝ} {J : ℝ≥0∞}
    {E : Set (Config (spine a₀) × PhasePoint)} {q : RoughPin}
    {u v₀ : spine a₀ → RoughPin} {z' z'' : PhasePoint}
    {U : RoughSpatialField} {m₁ : ℕ}
    {clock : (spine a₀ → RoughPin) → ℝ}
    (mp : 0 ≤ M₁) (wide : 2*w.p.lam ≤ μ₀)
    (bd : Board w (B:=F.extended) cal A.A Z M₁ μ₁ (A.ψ/1000) μ₀ n m₁)
    (card : Fintype.card a₀.J.verts ≤ m₁)
    (fld : TreeVolume.Kick.FieldOnInterval F.extended U)

/-- True center of the initialization ball, with the same particle labels
as the chord test. The auxiliary field and the comparison cannot depend
on a choice of representative in a projected set. -/
def Center (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Z M Q : ℝ) (h : Anchor.Mount a₀) (P : GroupSystem n)
    (u : spine a₀ → RoughPin) (z : PhasePoint) :=
  ∃ (e : LocalEdge P) (Λ : Finset ℝ) (d m₀ : ℝ),
    Dates.Ready cal A w.p Λ d m₀ P ∧ ¬Marks.marked F.base A.ψ e ∧
    Setup w F.extended A.A Z μ₁ μ₀ P e h.toFrame (code a₀) u ∧
    (u h.slot).1 ≤ P.t₁ ∧
    (P.N^(-A.ψ/100) ≤ primary e → (u h.slot).1 ∈ Dates.band e M) ∧
    e.initialScale ≤ Q ∧ z = history P (date h.toFrame u) e.left

include mp wide bd card fld in
lemma comparison (o : Center F w cal A Z M₁ Q₀ h P u z₁)
    (close : ‖z'-z₁‖ ≤ R (2*μ₁) n) :
    AnchorFlight.Conclusion h.toFrame F.extended U P (code a₀) u
      (motion h.toFrame (B:=F.extended) cal Z n u z') (fee (B:=F.extended) cal M₁ m₁)
      (AnchorFlight.reach (B:=F.extended) cal Z) μ₁ := by
  obtain ⟨e,Λ,d,m₀,r,b,t,l,y,_,rfl⟩ := o
  obtain ⟨_,g,s⟩ := measured (B:=F.extended) r mp wide b t.large l y
  exact estimate t bd card g s fld close

end
end CoulombR12.MeasuredChord
