import CoulombR12.ChordFlight.Light

/-! Root the retained tree at the distinguished slot and identify its oriented labels. -/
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
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}

open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}

lemma mount (mem : j ∈ internal a₀) :
    ∃ h : Anchor.Mount a₀, h.slot.val = j := by
  let t : Core a₀.q a₀.J := ⟨j,(Seeds.inside_mem j).mp mem⟩
  let c := actualLayout (Seat.zero a₀)
  obtain ⟨x,y,r⟩ : ∃ x y, c.edge t = s(x,y) := ⟨_,_,rfl⟩
  exact ⟨⟨⟨c,x,y,t,r⟩,rfl⟩,rfl⟩

lemma mem (i : Core a₀.q a₀.J) : i.val ∈ internal a₀ :=
  (Seeds.inside_mem i.val).mpr i.property

lemma inj : Injective (code a₀) := fun _ _ e => Subtype.ext (Subtype.ext e)

lemma restore_name {k : Ed a₀.q} (e : label a₀.q k = s(code a₀ x₀,code a₀ y₀)) :
    k.val = s(x₀.val,y₀.val) :=
  Sym2.map.injective (f:=fun x : H.verts => x.val) Subtype.val_injective e

lemma root (h : Anchor.Mount a₀) :
    label a₀.q h.slot.val = s(code a₀ h.left,code a₀ h.right) := by
  rw [←name_local (Seat.zero a₀),←h.fixed,h.names]
  rfl

lemma spoke (m : h.free x₀) :
    s(x₀,h.pred x₀) = h.layout.edge (h.idx x₀) := by
  rw [←h.out_line,h.out_idx m.1]

lemma spoke_adj (m : h.free x₀) :
    (twig a₀.q a₀.J).Adj x₀ (h.pred x₀) := by
  have a := h.layout.edge_mem (h.idx x₀)
  rw [←spoke m] at a
  exact a

lemma spoke_name (m : h.free x₀) : label a₀.q (h.idx x₀).val =
    s(code a₀ x₀,code a₀ (h.pred x₀)) := by
  rw [←name_local (Seat.zero a₀),←h.fixed,←spoke m]
  rfl

lemma idx_ne (m : h.free x₀) : (h.idx x₀).val ≠ h.slot.val := by
  intro e
  have z := (h.free_iff _).mp ((h.out_idx m.1).symm ▸ m : h.free (h.out (h.idx x₀)))
  exact z (Subtype.ext e)

lemma distinct (m : h.free x₀) (b : h.free y₀) (ne : x₀ ≠ y₀) :
    (h.idx x₀).val ≠ (h.idx y₀).val := fun e => ne
  ((h.out_idx m.1).symm.trans ((congrArg h.out (Subtype.ext e)).trans (h.out_idx b.1)))

end
end CoulombR12.ChordFlight
