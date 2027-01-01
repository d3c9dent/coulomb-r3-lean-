import CoulombR12.Unforced.Tariff

/-! Restricting a rooted cut to the designated connected subtree. -/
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

/- A forest edge towards its assigned root remains internal. -/
include r₁ in
lemma parent_edge (hx : x ∈ a₀.J.verts)
    (p : (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S).L.parent x = some y) :
    s(y,x) ∈ a₀.J.edgeSet := by
  have r := r₁.pay.1.tree
  have a : a₀.q.order.forest.Adj y x := r.adj p
  have hm : a₀.q.order.z x ∈ a₀.J.verts := by
    obtain ⟨_,_,_,_,g,_⟩ := r₁
    obtain ⟨_,_,_,_,_,_,h,_⟩ := g.info
    exact h x x (Reachable.refl _) hx
  by_contra out
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp a₀.tree.2 (a₀.sub a))
  have f : a₀.q.order.forest.deleteEdges {s(y,x)} ≤ a₀.q.tree.deleteEdges {s(y,x)} :=
    fun _ _ e => deleteEdges_adj.mpr ⟨a₀.sub (deleteEdges_adj.mp e).1,(deleteEdges_adj.mp e).2⟩
  have g : a₀.q.tree ⊓ a₀.J.spanningCoe ≤ a₀.q.tree.deleteEdges {s(y,x)} := by
    intro u v e
    refine deleteEdges_adj.mpr ⟨e.1,fun q => out ?_⟩
    rw [←show s(u,v) = s(y,x) from q]
    exact e.2
  exact ((r.to_path p).mono f).symm.trans ((a₀.held.connect _ hm _ hx).mono g)

lemma earlier (hr : root ∈ a₀.J.verts) (m : Down a₀.q.tree root x y)
    (hy : y ∈ a₀.J.verts) : x ∈ a₀.J.verts := by
  obtain ⟨α,away⟩ := TreeVolume.orient a₀.tree root
  let e : Ed a₀.q := ⟨s(x,y),m.1⟩
  have d := Successive.down away e
  have eq : s(x,y) = s(α.child e,α.father e) := α.names e
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · have u := m.2
    rw [a,b] at u
    exact (u.not_ge d.2.le).elim
  have f : s(α.child e,α.father e) ∈ a₀.J.edgeSet := by
    rw [←α.names]
    exact (TreeVolume.internal_iff a₀.held away hr e).mpr (b ▸ hy)
  rw [a]
  exact a₀.J.edge_vert (show a₀.J.Adj _ _ from f).symm

lemma region_route (hr : root ∈ a₀.J.verts) (W : Set H.verts) :
    let V := part a₀.q.tree root W ∩ a₀.J.verts
    Restore.Route H V root (sectionTree a₀.q.tree V) := by
  intro V
  refine ⟨⟨Kept.home,hr⟩,fun _ _ a => a₀.span a.1,fun _ _ a => a.2.1,?_⟩
  rintro y ⟨hy,hi⟩
  change Kept a₀.q.tree root W y at hy
  induction hy with
  | home => exact Reachable.refl _
  | add h m n ih =>
    have f := earlier hr m hi
    exact (ih f).trans (Adj.reachable (G:=sectionTree a₀.q.tree V)
      ⟨m.1,⟨h,f⟩,⟨Kept.add h m n,hi⟩⟩)

end
end CoulombR12.Interior
