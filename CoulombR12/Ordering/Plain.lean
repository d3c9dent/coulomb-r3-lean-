import CoulombR12.Ordering.Assets

/-! Adapted from ATG CoordinatesPlain for R12 weights, matching, and rejection rules. -/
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

theorem plain_trace (a : Assets w B A b₀ k i H hn hc)
    (nd : X.Nodup) (cnt : X.length < 2*w.g)
    (sub : blk w B A H hn hc i ≤ H.coe.deleteEdges {e | e ∈ X})
    (ac : (H.coe.deleteEdges {e | e ∈ X}).IsAcyclic)
    (ass : Assignment (H.coe.deleteEdges {e | e ∈ X}) z)
    (s : Sealed H.coe (blk w B A H hn hc i) (cost B A H hn hc) (Moments.times B A H hn hc)
      P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) 0 X z) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.omitted = X.toFinset ∧
        c.π.middle = none ∧ c.π.inside = [] ∧ c.z = z := by
  let R := blk w B A H hn hc i
  let F := H.coe.deleteEdges {e | e ∈ X}
  let L := gauge F R z (fun _ => 0) (fun _ => 0)
  have t : Basis L F R z (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub a.limits.mt _ _
  obtain ⟨l,h,m,n⟩ := from_sealed (chart_id R) t.rooted a.limits
    (direct w B A k i H F hn hc) s nd (by omega) (row_id t.toDirected)
  let c : Order H := ⟨⟨l,none,[]⟩,R,z⟩
  have eq : c.π.omitted = X.toFinset := by simp [c,Plan.omitted,Plan.core,m]
  have f : c.forest = F := forest_eq _ eq
  have good := Coordinates.Range.Order.sound w c ac ass sub a.limits.mt rfl eq
    (fun e v => (sealed_mem s e v).1) cnt.le
    (by simp [c,Plan.count]; omega) (by simp [c])
  refine ⟨c,⟨good,rfl,?_⟩,eq,rfl,rfl,rfl⟩
  constructor
  · unfold Order.blank
    rw [f]
    rw [show c.π.core = ∅ by simp [c,Plan.core] ]
    rw [Nat.zero_add] at h
    exact h
  · exact .nil _

theorem Assets.plain (a : Assets w B A b₀ k i H hn hc) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.middle = none ∧ c.π.inside = [] ∧
      ∃ X, X.Nodup ∧ c.π.omitted = X.toFinset ∧ (restoreBridges H.coe X).IsTree := by
  obtain ⟨Y,rfl,_,⟨X,d,l,sub,ac,tree,z,b,s⟩,_⟩ := a.reduce
  obtain ⟨c,g,m,u,v,_⟩ := plain_trace a d l sub ac b s
  exact ⟨c,g,u,v,X,d,m,tree⟩

end
end CoulombR12.Ordering
