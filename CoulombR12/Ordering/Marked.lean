import CoulombR12.Ordering.Paths
import CoulombR12.Ordering.Limits

/-! All marks survive, including those that are not contracted. No synchronization route contains a mark. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

variable {m₀ : Mode H} {q : Branch H} {j₀ : Sym2 H.verts}
    {C : Finset (Sym2 H.verts)} {v₀ : Sym2 (Fin n)}
    {req : Pins.Request n} {τ : Pins.Times n}

variable (v : Moments.Lane cal A w Λ d M i P) (h : Bounds w cal A k K d n)
    (res : Result w B A k i hn hc m₀ q) (ok : Permit w B A b₀ k hn hc m₀)
include v h

theorem off_path (g : Generated w B A k i hn hc c) (m : v₀ ∈ c.paths) :
    v₀ ∈ H.edgeSet ∧ v₀ ∈ Pins.loopSupport H k ∧ ¬marked B A.ψ (labels hn hc v₀) := by
  obtain ⟨j,hj,E,e,f,ch,t,hf,_,rfl⟩ := g.support m
  have a := h _ v.index _ hj
  rw [← v.data.size] at a
  exact ⟨ch.inside hf,Finset.mem_image.mpr ⟨f,PinMoment.mem_short ch.loop t hf,rfl⟩,ch.off v a hf⟩

include res ok
theorem off_omitted (m : j₀ ∈ q.order.π.omitted) :
    ¬marked B A.ψ (edge H hn hc j₀) := by
  by_cases prescribed : q.order.π.middle = some j₀
  · exact res.prescribed ok j₀ prescribed
  rcases res.gen.omitted j₀ m prescribed v.data.jump.one with small|⟨_,t,y⟩
  · exact v.unmarked (small.trans (Real.rpow_le_rpow_of_exponent_le v.data.jump.one
      (Pruning.upper w 0 0).2))
  obtain ⟨j,hj,b⟩ := res.gen.batch t
  obtain ⟨E,ch,_,_⟩ := b _ y
  have a := h _ v.index _ hj
  rw [← v.data.size] at a
  exact ch.off v a ch.mem

theorem survives (m : j₀ ∈ H.coe.edgeSet) (tag : marked B A.ψ (edge H hn hc j₀)) :
    j₀ ∈ q.order.forest.edgeSet ∧ j₀ ∈ q.tree.edgeSet := by
  have kept : j₀ ∈ q.order.forest.edgeSet := by
    rw [Order.forest,Plan.tree,SimpleGraph.edgeSet_deleteEdges]
    exact ⟨m,fun z => off_omitted v h res ok z tag⟩
  exact ⟨kept,SimpleGraph.edgeSet_mono res.sub.1 kept⟩

theorem all_marks (m : v₀ ∈ H.edgeSet) (tag : marked B A.ψ (labels hn hc v₀)) :
    ∃ j : Sym2 H.verts, embedEdge H j = v₀ ∧ j ∈ q.order.forest.edgeSet ∧ j ∈ q.tree.edgeSet := by
  induction v₀ using Sym2.inductionOn with
  | _ x y =>
    have adj : H.Adj x y := m
    let x' : H.verts := ⟨x,H.edge_vert adj⟩
    let y' : H.verts := ⟨y,H.edge_vert (H.adj_symm adj)⟩
    exact ⟨s(x',y'),rfl,survives v h res ok (j₀:=s(x',y')) m tag⟩

end
end CoulombR12.Ordering
