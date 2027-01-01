import CoulombR12.Ordering.SeedOrder

/-! Adapted from ATG CoordinatesSpec for R12 weights, matching, and rejection rules. -/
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

variable (a₁ : Assets w B A b₀ k i H hn hc) (s : SeedInfo w B A b₀ k hn hc J p)
include a₁ s

theorem Assets.specified (o : J.verts) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.middle = p.map (embedEdge J) ∧
      ∃ X Y, let L := removals J X Y
             let U := leftOver J X Y
             let T := restoreBridges H.coe L
             c.π.omitted = L.toFinset ∧ L.Nodup ∧ T.IsTree ∧
             covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧
             c.π.outside.length ≤ X.length ∧ c.π.outside.length + Y.length < 2*w.g ∧
             T ⊓ J.spanningCoe = restoreBridges J.spanningCoe (Y.map (embedEdge J)) ∧
             (∀ x y, U.Reachable x y → y ∈ J.verts → c.z x ∈ J.verts) ∧
             (∀ u v, u ∈ J.verts → v ∈ J.verts → ∀ t : U.Walk u v, t.IsPath →
               ∀ e ∈ t.edges, e ∈ J.edgeSet) ∧
             eight J T ∧
             (∀ f, p = some f → embedEdge J f ∈ L ∧ embedEdge J f ∉ T.edgeSet) ∧
             (p = none → graphNullity J.coe = 1 → ∃ x, Y = [x] ∧ x ∈ cyclic J.coe ∧
               ∀ e ∈ cyclic J.coe, cost B A H hn hc (embedEdge J x) ≤ cost B A H hn hc (embedEdge J e)) := by
  obtain ⟨X,Y,P₀,j,js,_,ac,_,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s o
  have log : PairedLog J (blk w B A H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (Moments.times B A H hn hc) P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  obtain ⟨c,g,eq,m,root,pj,x,y⟩ := seed_order a₁ s sub tree ori sz bound log
  refine ⟨c,g,m,X,Y,eq,nd,restore,x,y,pj.trans_le js,by rw [pj]; exact bound,res,
    by rw [root]; exact stay,path,long,ask,?_⟩
  intro r rank
  obtain ⟨x,l,m,b,_⟩ := least r rank
  exact ⟨x.val,l,m,b⟩

end
end CoulombR12.Ordering
