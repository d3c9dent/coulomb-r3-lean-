import CoulombR12.ChordFlight.Avoid
import CoulombR12.Repeated.Retained

/-! Bound the number of transfers. All incident forces except the fixed pair are light, including those leaving the graph. -/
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

open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}

open SimpleGraph
lemma short (h : Anchor.Mount a₀) (y : a₀.J.verts) :
    depth h y ≤ (internal a₀).card := by
  have d := VelocityTest.path_short a₀.twigs h.left y
  let f := h.layout.reindex h.left h.right
  have c : Fintype.card {x // x ≠ h.left} ≤ (internal a₀).card := by
    rw [←Fintype.card_congr f,←Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun i => (⟨i.val,mem i⟩ : ↥(internal a₀)))
      (fun _ _ p => Subtype.ext (congrArg (fun x : ↥(internal a₀) => x.val) p))
  rw [Fintype.card_subtype_compl (fun x => x = h.left),Fintype.card_subtype_eq] at c
  unfold depth
  omega

variable {w₀ : Monitor.Targets} {x₁ : CoulombR3.Section4.Marginal.Free n}
    (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (gr : Admission.terminal w F.base A β η k (labels hn hc) (graphOf a₀))
    (sp : IntervalRemaining.Upper F A a₀ hn hc (label a₀.q h.slot.val) χ)
    (low₀ : η ≤ χ)
include tr gr sp low₀ in
lemma incident (u : a₀.J.verts) (b : code a₀ u ≠ i)
    (no : s(code a₀ u,i) ≠ s(code a₀ h.left,code a₀ h.right)) :
    bulkWeight P F.base.T A.A (code a₀ u) i ≤ (n:ℝ)^χ := by
  rw [Graph.reads tr.setup.toSetup (B:=F.base) tr.first.mem.2 A hn hc _ _ b]
  refine (Incidence.physical tr _).trans ?_
  by_cases a : s(code a₀ u,i) ∈ (graphOf a₀).edgeSet
  · exact sp.small _ a (by rwa [root])
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by
    exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ)) low₀)
  by_contra! p
  have g : (⊤ : SimpleGraph (Fin n)).Adj (code a₀ u) i := b
  exact gr.2.2 _ (.inl ⟨code a₀ u,⟨u.val,u.property,rfl⟩,i,g,a,p,rfl⟩)

include tr gr sp low₀ in
lemma ordinary (f : h.free x₀) :
    untouched w F.base A.A χ P (code a₀ x₀) ∅ := by
  intro i c _
  refine incident tr gr sp low₀ _ c ?_
  intro p
  rcases Sym2.eq_iff.mp p with e|e
  · exact f.1 (inj e.1)
  exact f.2 (inj e.1)

include tr gr sp low₀ in
lemma isolated :
    untouched w F.base A.A χ P (code a₀ h.left) {code a₀ h.right} ∧
      untouched w F.base A.A χ P (code a₀ h.right) {code a₀ h.left} := by
  constructor
  · intro i b z
    refine incident tr gr sp low₀ _ b ?_
    intro p
    rcases Sym2.eq_iff.mp p with e|e
    · exact z (Finset.mem_singleton.mpr e.2)
    exact h.ne (inj e.1)
  intro i b z
  refine incident tr gr sp low₀ _ b ?_
  intro p
  rcases Sym2.eq_iff.mp p with e|e
  · exact h.ne (inj e.1.symm)
  exact z (Finset.mem_singleton.mpr e.2)

end
end CoulombR12.ChordFlight
