import CoulombR12.ChordFlight.Choice
import CoulombR12.ChordFlight.Ring

/-! Certify exactly the cyclic tree indices used by each volume estimate. -/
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

open SimpleGraph
lemma Line.cycle (v : Line h x₀ y₀) (e : loose a₀ (x₀,y₀)) :
    Ring a₀.J (label a₀.q (h.idx x₀).val) ∧
      Ring a₀.J (label a₀.q (h.idx (h.pred x₀)).val) := by
  obtain ⟨f,z,q,_⟩ := v
  refine ⟨retained f (q.mono (by simp)) e,on_cycle z (q.mono (by simp)) ?_⟩
  have b := spoke_adj f
  have ne : x₀ ≠ h.pred x₀ := b.ne
  refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨b.1.symm,?_⟩))
    (Adj.reachable (deleteEdges_adj.mpr ⟨e.1,?_⟩))
  · intro g
    have d := mem_singleton_iff.mp g
    rw [Sym2.eq_swap,spoke f,spoke z] at d
    exact distinct f z ne (congrArg Subtype.val (h.edge_injective d))
  intro g
  apply e.2
  have u : s(x₀,y₀) ∈ (twig a₀.q a₀.J).edgeSet := by
    rw [mem_singleton_iff.mp g]
    exact spoke_adj z
  exact (show (twig a₀.q a₀.J).Adj _ _ from u).2

lemma Split.cycle (v : Split h x₀ y₀) (e : loose a₀ (x₀,y₀)) :
    Ring a₀.J (label a₀.q (h.idx x₀).val) ∧ Ring a₀.J (label a₀.q (h.idx y₀).val) := by
  obtain ⟨f,z,q,r⟩ := v
  have ne : x₀ ≠ y₀ := e.1.ne
  exact ⟨retained f (previous z ne.symm (r.mono (by simp))) e,
    retained z (previous f ne (q.mono (by simp))) (reverse e)⟩

lemma Angle.cycle (v : Angle h x₀ y₀) (e : loose a₀ (x₀,y₀)) :
    Ring a₀.J (label a₀.q (h.idx x₀).val) :=
  retained v.1 (ends v.2.1) e

end
end CoulombR12.ChordFlight
