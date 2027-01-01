import CoulombR12.PairFlight.Measure

/-! Integration of the returning child over the signed pin and the rest of the tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairFlight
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
open SelectedPins (lift cost active one pin density sign)
variable {W₀ : (Ed a₀.q → RoughPin) → GroupSystem n → Prop}
    (live : ∀ g, B g → ∃ P, W₀ g P)

include r₀ off len pn in
theorem price_one (L : Volume.Shell a₀.q) (m₀ : h.free x₀)
    (p : Triangle.Affordable F w cal A D₁ n)
    (i j : Fin n) (E : Set RoughPin)
    (f : (signed h x₀ '' E) → GroupSystem n)
    (data : ∀ e, Row chk w cal χ m i j (f e) e.val)
    (same : ∀ e e', ChordFlight.Near (f e) (f e') j (ChordData.sharp n)) :
    laws w cal A v L a₀.F (h.idx x₀).val E ≤ power n (-Initial.ud) := by
  let U := signed h x₀ '' E
  refine (measure_mono (subset_preimage_image (signed h x₀) E)).trans
    (((sign cal A L v h x₀).measure_preimage_le U).trans ?_)
  obtain ⟨μ,iμ,u⟩ := density r₀ len off L m₀
  refine (u U).trans ?_
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_right (measure (μ:=μ) pn f data same
    (Volume.extent_pos w F.base)) _).trans p


include r₀ len off sz pn live in
theorem single (L : Volume.Shell a₀.q) (m₀ : h.free x₀)
    (p : Triangle.Affordable F w cal A D₁ n)
    (i j : Fin n)
    (data : ∀ g P, W₀ g P → Row chk w cal χ m i j P (SelectedPins.pin h x₀ g))
    (same : ∀ g g' P Q, W₀ g P → W₀ g' Q → Same h {x₀} g g' → ChordFlight.Near P Q j (ChordData.sharp n)) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0 (cost F w A J₀ n) B := by
  let J := (h.idx x₀).val
  apply lift r₀ off sz L {J} (Finset.singleton_subset_iff.mpr (active m₀))
  intro E me acts g
  rw [one me]
  let V := update g J ⁻¹' E
  let U := signed h x₀ '' V
  have ft (e : U) : ∃ q, q ∈ V ∧ signed h x₀ q = e.val := e.property
  choose q mq eq using ft
  let G (e : U) := update g J (q e)
  choose f hf using (fun e : U => live (G e) (acts _ (mq e)))
  refine price_one r₀ len off pn L m₀ p i j V f (chk:=chk) (m:=m) ?_ ?_
  · intro e
    have b : SelectedPins.pin h x₀ (G e) = e.val := by
      unfold SelectedPins.pin G J
      rw [update_self]
      exact eq _
    exact b ▸ data _ _ (hf e)
  intro e e'
  refine same _ _ _ _ (hf e) (hf e') ?_
  intro v hv ne
  have d := distinct hv m₀ (show v ≠ x₀ from ne)
  exact (update_of_ne d _ _).trans (update_of_ne d _ _).symm

end
end CoulombR12.PairFlight
