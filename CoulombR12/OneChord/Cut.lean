import CoulombR12.SelectedPins.Select

/-! The one chord estimate needs only the chosen fundamental path. Work in the tree, before adjoining any chords. -/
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


/-- Membership in the unique path, in cut form. -/
def Separates (h : Anchor.Mount a₀) (x y i : a₀.J.verts) :=
  ¬ ((twig a₀.q a₀.J).deleteEdges {s(i,h.pred i)}).Reachable x y

lemma flip (s : Separates h x₀ y₀ z₀) : Separates h y₀ x₀ z₀ := fun t => s t.symm

lemma edge (s : Separates h x₀ y₀ z₀) :
    s(z₀,h.pred z₀) ∈ (treePath _ a₀.twigs x₀ y₀).edges := by
  let p := treePath _ a₀.twigs x₀ y₀
  by_contra k
  apply s
  have sub : ∀ e ∈ p.edges, e ∈ ((twig a₀.q a₀.J).deleteEdges {s(z₀,h.pred z₀)}).edgeSet := by
    intro e m
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet m,fun z => k ((Set.mem_singleton_iff.mp z) ▸ m)⟩
  exact ⟨p.transfer _ sub⟩

lemma uncut (v : h.free z₀) (q : Quiet h {z₀} y₀) :
    ((twig a₀.q a₀.J).deleteEdges {s(z₀,h.pred z₀)}).Reachable y₀ h.left := by
  apply q (fun i => ((twig a₀.q a₀.J).deleteEdges {s(z₀,h.pred z₀)}).Reachable i h.left)
  · intro i e
    by_cases b : i = h.left
    · rw [b]
    have c : i = h.right := by by_contra z; exact e ⟨b,z⟩
    rw [c]
    have t := h.layout.edge_mem h.slot
    rw [h.names] at t
    refine Adj.reachable (deleteEdges_adj.mpr
      ⟨(show (twig a₀.q a₀.J).Adj _ _ from t).symm,?_⟩)
    intro u
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp u) with u|u
    · exact v.2 u.1.symm
    exact v.1 u.2.symm
  intro i f m p
  refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨(spoke_adj f),?_⟩)) p
  intro e
  have d := mem_singleton_iff.mp e
  rw [spoke f,spoke v] at d
  exact distinct f v m (congrArg Subtype.val (h.edge_injective d))

lemma separate (f : h.free x₀) (q : Quiet h {x₀} y₀) :
    Separates h x₀ y₀ x₀ := by
  intro m
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp a₀.twigs.isAcyclic (spoke_adj f))
  exact (m.trans (uncut f q)).trans (uncut f (ChordFlight.self_pred f)).symm

end
end CoulombR12.OneChord
