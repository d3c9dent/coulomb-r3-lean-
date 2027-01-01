import CoulombR12.ChordFlight.Avoid

/-! A variable pin on the bypassed path lies on a cycle. No lower weight bound is requested on bridges. -/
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

lemma Quiet.connected (v : h.free z₀) (q : Quiet h {z₀} y₀) :
    (a₀.J.coe.deleteEdges {s(z₀,h.pred z₀)}).Reachable y₀ h.left := by
  apply q (fun i => (a₀.J.coe.deleteEdges {s(z₀,h.pred z₀)}).Reachable i h.left)
  · intro i e
    by_cases b : i = h.left
    · rw [b]
    have c : i = h.right := by by_contra z; exact e ⟨b,z⟩
    rw [c]
    have t := h.layout.edge_mem h.slot
    rw [h.names] at t
    refine Adj.reachable (deleteEdges_adj.mpr
      ⟨(show (twig a₀.q a₀.J).Adj _ _ from t).1.symm,?_⟩)
    intro u
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp u) with u|u
    · exact v.2 u.1.symm
    exact v.1 u.2.symm
  intro i f m p
  refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨(spoke_adj f).1,?_⟩)) p
  intro e
  have d := mem_singleton_iff.mp e
  rw [spoke f,spoke v] at d
  exact distinct f v m (congrArg Subtype.val (h.edge_injective d))

lemma on_cycle (f : h.free z₀) (q : Quiet h {z₀} y₀)
    (path : (a₀.J.coe.deleteEdges {s(z₀,h.pred z₀)}).Reachable z₀ y₀) :
    Ring a₀.J (label a₀.q (h.idx z₀).val) := by
  refine ⟨s(z₀,h.pred z₀),Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr (spoke_adj f).1,?_⟩,?_⟩
  · intro m
    exact isBridge_iff.mp m ((path.trans (q.connected f)).trans
      ((self_pred f).connected f).symm)
  rw [spoke_name f]
  rfl

lemma retained (f : h.free x₀) (q : Quiet h {x₀} y₀) (e : loose a₀ (x₀,y₀)) :
    Ring a₀.J (label a₀.q (h.idx x₀).val) := by
  apply on_cycle f q
  refine Adj.reachable (deleteEdges_adj.mpr ⟨e.1,?_⟩)
  intro g
  apply e.2
  have b : s(x₀,y₀) ∈ (twig a₀.q a₀.J).edgeSet := by
    rw [mem_singleton_iff.mp g]
    exact spoke_adj f
  exact (show (twig a₀.q a₀.J).Adj _ _ from b).2

end
end CoulombR12.ChordFlight
