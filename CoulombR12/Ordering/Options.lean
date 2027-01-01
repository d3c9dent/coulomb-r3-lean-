import CoulombR12.Ordering.Spec

/-! Adapted from ATG CoordinatesOptions for R12 weights, matching, and rejection rules. -/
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
variable {n g k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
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

def Permit (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (b₀ : ℝ) (k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Mode H → Prop
  | .plain => True
  | .specified J _ p => SeedInfo w B A b₀ k hn hc J p

def Honors (B : VlasovBackground) (A : Settings) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (q : Branch H) : Mode H → Prop
  | .plain => q.order.π.inside = []
  | .specified J _ p =>
    ∃ X Y, q.deleted = removals J X Y ∧ covered q.order.π.outside = X.toFinset ∧
      q.order.π.core = lift Subtype.val Y ∧
      q.tree ⊓ J.spanningCoe = restoreBridges J.spanningCoe (Y.map (embedEdge J)) ∧
      (∀ x y, q.order.forest.Reachable x y → y ∈ J.verts → q.order.z x ∈ J.verts) ∧
      (∀ u v, u ∈ J.verts → v ∈ J.verts → ∀ t : q.order.forest.Walk u v, t.IsPath →
         ∀ e ∈ t.edges, e ∈ J.edgeSet) ∧
      eight J q.tree ∧ (∀ f, p = some f → embedEdge J f ∈ q.deleted ∧ embedEdge J f ∉ q.tree.edgeSet) ∧
      (p = none → graphNullity J.coe = 1 → ∃ x, Y = [x] ∧ x ∈ cyclic J.coe ∧
        ∀ e ∈ cyclic J.coe, cost B A H hn hc (embedEdge J x) ≤ cost B A H hn hc (embedEdge J e))

structure Result (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (k i : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (m : Mode H) (q : Branch H) : Prop where
  gen : Generated w B A k i hn hc q.order
  choice : q.order.π.middle = Given H m
  nd : q.deleted.Nodup
  eq : q.order.π.omitted = q.deleted.toFinset
  tree : q.tree.IsTree
  info : Honors B A hn hc q m

variable {m : Mode H} {q : Branch H}
theorem Assets.result (h : Assets w B A b₀ k i H hn hc) (m : Mode H)
    (p : Permit w B A b₀ k hn hc m) :
    ∃ q, Result w B A k i hn hc m q := by
  cases m with
  | plain =>
    obtain ⟨c,g,u,v,X,d,r,t⟩ := h.plain
    exact ⟨⟨c,X⟩,g,u,d,r,t,v⟩
  | specified J o r =>
    obtain ⟨c,g,m,X,Y,eq,nd,t,a,b,_,_,res,root,path,long,off,least⟩ := h.specified p o
    have e : c.forest = leftOver J X Y := forest_eq _ eq
    rw [← e] at root path
    exact ⟨⟨c,removals J X Y⟩,g,m,nd,eq,t,X,Y,rfl,a,b,res,root,path,long,off,least⟩

end
end CoulombR12.Ordering
