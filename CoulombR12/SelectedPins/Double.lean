import CoulombR12.SelectedPins.Single

/-! Two ordinary readings are integrated in the order upper edge then lower edge on a chain, or one on each branch. -/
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

variable {W₀ : (Ed a₀.q → RoughPin) → GroupSystem n → Prop}
    (live : ∀ g, B g → ∃ P, W₀ g P)

include r₀ len off sz pn live in
theorem double (L : Volume.Shell a₀.q) (m₀ : h.free x₀) (m₁ : h.free y₀) (ne : y₀ ≠ x₀)
    (p : DoubleLaunch.Affordable F w cal A n) (line : Bool) (i j z o : Fin n)
    (data : ∀ g P, W₀ g P → DoubleLaunch.Trace line w cal χ i j z o P (pin h y₀ g) (pin h x₀ g))
    (same : ∀ g g' P Q, W₀ g P → W₀ g' Q → Same h {x₀,y₀} g g' → Triangle.common P Q z o) :
    allows (laws w cal A v L a₀.F) (internal a₀ \ {h.slot.val}) 0 (cost F w A J₀ n) B := by
  let I := (h.idx y₀).val
  let J := (h.idx x₀).val
  have ij : I ≠ J := distinct m₁ m₀ ne
  refine lift r₀ off sz L {I,J}
    (Finset.insert_subset (active m₁) (Finset.singleton_subset_iff.mpr (active m₀))) ?_
  intro E me acts g
  rw [pair me ij]
  let V := two g I J ⁻¹' E
  let t := Prod.map (signed h y₀) (signed h x₀)
  let U := t '' V
  have ft (e : U) : ∃ q, q ∈ V ∧ t q = e.val := e.property
  choose q mq eq using ft
  let G (e : U) := two g I J (q e)
  choose f hf using (fun e : U => live (G e) (acts _ (mq e)))
  refine price_two r₀ len off pn L m₁ m₀ p line i j z o V f ?_ ?_
  · intro e
    have b : pin h x₀ (G e) = e.val.2 := by
      change signed h x₀ (update (update g I (q e).1) J (q e).2 J) = _
      rw [update_self]
      exact congrArg Prod.snd (eq e)
    have a : pin h y₀ (G e) = e.val.1 := by
      change signed h y₀ (update (update g I (q e).1) J (q e).2 I) = _
      rw [update_of_ne ij,update_self]
      exact congrArg Prod.fst (eq e)
    rw [←a,←b]
    exact data _ _ (hf e)
  intro e e'
  refine same _ _ _ _ (hf e) (hf e') ?_
  intro v hv ne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ne
  have d : (h.idx v).val ≠ I := distinct hv m₁ ne.2
  have c : (h.idx v).val ≠ J := distinct hv m₀ ne.1
  simp only [G,two,update_of_ne d,update_of_ne c]

end
end CoulombR12.SelectedPins
