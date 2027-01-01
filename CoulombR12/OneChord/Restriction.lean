import CoulombR12.OneChord.Marginal

/-! Compact admissibility, with roots and histories existentially quantified and the absolute initialization held fixed. -/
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


open Specification (Core)
open Anchor (merge rest Others)
open AnchorVolume (admits restricted Sections)
variable {Y K r : ℝ} {J : ℝ≥0∞}
    {E : Set (TreeVolume.Config (spine a₀) × PhasePoint)}
    {q : RoughPin} {z : PhasePoint}

lemma section_cost {ν : Ed a₀.q → Measure RoughPin}
    [∀ i : others h, SigmaFinite (ν i.val)] (m : IsCompact E)
    (b₀ : allows ν (others h) 0 J (fun g => (join h q g,z) ∈ admits E r)) :
    (∫⁻ v, restricted E r (fun _ => 1) (merge h.slot q v,z)
      ∂rest (onTree a₀ ν) h.slot) ≤ J := by
  rw [←marginal h q ν (fun p => restricted E r (fun _ => 1) (p,z))]
  let U := (fun g => (join h q g,z)) ⁻¹' admits E r
  have meas : MeasurableSet U :=
    ((join_m h q).prodMk measurable_const)
      (AnchorVolume.admits_compact m r).measurableSet
  have eq : (fun g => restricted E r (fun _ => 1) (join h q g,z)) =
      U.indicator (fun _ => 1) := by
    funext g
    simp only [restricted,Set.indicator,U,mem_preimage]
  rw [eq]
  exact b₀ U meas (fun _ e => e)

include off r₀ in
lemma finite (L : Volume.Shell a₀.q) (i : others h) :
    IsFiniteMeasure (laws w cal A v L a₀.F i.val) := by
  obtain ⟨m,t⟩ := Finset.mem_sdiff.mp i.property
  obtain ⟨u,j⟩ := off _ m (by simpa using t)
  rw [Volume.price_eq _ _ _ _ _ _ _ j,ite_eq_right u,one_smul]
  exact ⟨(r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi i.val).mass.trans_lt
    ENNReal.ofReal_lt_top⟩

end
end CoulombR12.OneChord
