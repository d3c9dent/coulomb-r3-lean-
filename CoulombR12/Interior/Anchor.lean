import CoulombR12.Interior.Variation

/-! Paired internal anchors at the two admissible stops. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

variable (r₁ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
    v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
      v₂ 0 a₀.F a₀.S Q)
    (pr : Proper a₀.q.order)
variable (mv : Moved a₀ v₁ v₂)

include r₁ r₂ pr mv in
theorem block (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts) (e : a₀.q.order.R.Adj x y) :
    (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S).L.anchor x =
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S).L.anchor x := by
  let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
  let c' := scene a₀.q a₀.i v₂ 0 a₀.F a₀.S
  have r := r₁.pay.1.tree
  have r' := r₂.pay.1.tree
  obtain ⟨z,hd,rx,_⟩ := r.rooted.entry x
  have hz : z ∈ a₀.J.verts := by
    rcases Reduction.Blocks.pair_reach a₀.sound.mt rx with rfl|m
    · exact hx
    exact (show z = y from a₀.sound.mt _ _ _ m.symm e).symm ▸ hy
  rw [←r.rooted.anchor rx,←r'.rooted.anchor rx]
  cases p : c.L.parent z with
  | none => exact home r₁ r₂ pr mv hz (r.root_iff.mp p)
  | some u =>
    have no : ¬a₀.q.order.R.Adj z u := fun a => hd u p a.reachable
    have p' : c'.L.parent z = some u := p
    have v : putTimes a₀.q v₁ s(u.val,z.val) = putTimes a₀.q v₂ s(u.val,z.val) := by
      by_contra ne
      have sing := variation r₁ r₂ mv s(u,z) (r.adj p) (parent_edge r₁ hz p) ne z
        (Sym2.mem_mk_right ..)
      rcases Reduction.Blocks.pair_reach a₀.sound.mt rx with rfl|m
      · exact sing _ e
      exact sing _ m
    rw [Layout.anchor,Layout.anchor,r.other p no,r'.other p' no]
    exact congrArg (fun t : ℝ => max t 0) v

lemma ends (α : Orientation a₀.q) (h : j ∈ Seeds.internal a₀) :
    α.child j ∈ a₀.J.verts ∧ α.father j ∈ a₀.J.verts := by
  have m := (Chords.inside_mem _).mp h
  rw [α.names] at m
  have e : a₀.J.Adj (α.child j) (α.father j) := m
  exact ⟨a₀.J.edge_vert e,a₀.J.edge_vert e.symm⟩

end
end CoulombR12.Interior
