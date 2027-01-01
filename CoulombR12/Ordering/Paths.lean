import CoulombR12.Ordering.Moves
import CoulombR3.Section3.WindowSpine

/-! Every path registered for a synchronized removal is the unique forest route. In particular no omitted or prescribed edge can be a path edge. -/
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

namespace Generated
variable (g : Generated w B A k i hn hc c)
include g

theorem path {E : Finset (Sym2 H.verts)}
    (m : Replay.Move.group C ∈ c.moves) (s : j₀ ∈ C)
    (h : loopSet H.coe E) (a : j₀ ∈ E) (p : spine c.forest E j₀) :
    ∃ j < w.J, Moments.Chord B A (Scales.lo w i j) H hn hc E j₀ ∧ E.card ≤ k := by
  obtain ⟨j,hj,key⟩ := g.batch m
  obtain ⟨R,ch,r,b⟩ := key j₀ s
  have same : E = R := by
    ext e
    exact ⟨fun v => common_spine g.sound.ac ch.loop ch.mem r h p v,
      fun v => common_spine g.sound.ac h a p ch.loop r v⟩
  subst E
  exact ⟨j,hj,ch,b⟩

theorem support (m : v₀ ∈ c.paths) :
    ∃ j < w.J, ∃ E e f, Moments.Chord B A (Scales.lo w i j) H hn hc E e ∧
      E.card ≤ k ∧ f ∈ E ∧ f ∈ c.forest.edgeSet ∧ embedEdge H f = v₀ := by
  obtain ⟨C,t,e,s,E,h,a,p,f,v,ne,rfl⟩ := m
  obtain ⟨j,z,ch,b⟩ := g.path t s h a p
  exact ⟨j,z,E,e,f,ch,b,v,p _ v ne,rfl⟩

theorem disjoint (h : j₀ ∈ c.π.omitted) : embedEdge H j₀ ∉ c.paths := by
  intro m
  obtain ⟨_,_,_,_,f,_,_,_,s,e⟩ := g.support m
  have eq := embed_inj H e
  subst f
  rw [Order.forest,Plan.tree,SimpleGraph.edgeSet_deleteEdges] at s
  exact s.2 h

end Generated

theorem Result.sub (h : Result w B A k i hn hc m₀ q) :
    q.order.forest ≤ q.tree ∧ q.tree ≤ H.coe := by
  rw [Order.forest,forest_eq _ h.eq]
  exact ⟨survive ..,restoreBridges_le ..⟩

theorem Result.prescribed (h : Result w B A k i hn hc m₀ q)
    (ok : Permit w B A b₀ k hn hc m₀) (e : Sym2 H.verts) (s : q.order.π.middle = some e) :
    ¬marked B A.ψ (edge H hn hc e) := by
  rw [h.choice] at s
  cases m₀ with
  | plain => cases s
  | specified J o p =>
    change p.map (embedEdge J) = some e at s
    obtain ⟨f,b,rfl⟩ := Option.map_eq_some_iff.mp s
    exact ((show SeedInfo w B A b₀ k hn hc J p from ok).ask _ b).2.1

end
end CoulombR12.Ordering
