import CoulombR12.Successive.Order
import CoulombR3.Section3.SeedTime

/-! Locality of the chosen absolute and common measurements, including the prescribed omission. -/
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
open Coordinates.Range (LocalLock)
open Specification (Lengths core_inside)
open SimpleGraph (deleteEdges_le deleteEdges_adj)
include a₁ s

theorem seed_order_locked
    (sub : blk w B A H hn hc i ≤ leftOver J X Y)
    (ac : (leftOver J X Y).IsAcyclic) (ass : Assignment (leftOver J X Y) z)
    (lim : (removals J X Y).length ≤ 2*graphNullity H.coe) (steps : j + Y.length < 2*w.g)
    (log : PairedLog J (blk w B A H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (Moments.times B A H hn hc) P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) j z zi) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.omitted = (removals J X Y).toFinset ∧
        c.π.middle = p.map (embedEdge J) ∧ c.z = z ∧ c.π.outside.length = j ∧
        covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧ LocalLock c J := by
  let M₀ := blk w B A H hn hc i
  let F := leftOver J X Y
  let L := gauge F M₀ z (fun _ => 0) (fun _ => 0)
  have b : Basis L F M₀ z (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub a₁.limits.mt _ _
  obtain ⟨η,h⟩ := seed_end a₁ s F
  obtain ⟨π,u,lk⟩ := Replay.write_locked h log b.rooted b.toDirected (direct w B A k i H F hn hc) steps
  let c : Order H := ⟨π,M₀,z⟩
  have eq : c.π.omitted = (removals J X Y).toFinset := by
    change covered π.outside ∪ π.core = _
    rw [u.out,u.inn,removals,List.toFinset_append]
    rfl
  have f : c.forest = F := forest_eq _ eq
  have cnt : (removals J X Y).length ≤ 2*w.g :=
    lim.trans (Nat.mul_le_mul_left _ a₁.limits.rank.le)
  have lens : c.π.count ≤ 2*w.g := by
    change π.outside.length + π.inside.length ≤ _
    rw [u.pos]
    exact (Nat.add_le_add_left u.len j).trans steps.le
  have good := Coordinates.Range.Order.sound w c ac ass sub a₁.limits.mt rfl eq
    (PairedLog.inc h log s.pr) cnt lens u.dis
  refine ⟨c,⟨good,rfl,?_⟩,eq,u.middle,rfl,u.pos,u.out,u.inn,?_⟩
  · constructor
    · unfold Order.blank; rw [f]; exact u.outer
    · unfold Order.blank; rw [f]; exact u.inner
  unfold LocalLock Order.blank
  rw [f]
  exact lk

theorem seed_order_center (ey : Y = []) (ep : p = none)
    (sub : blk w B A H hn hc i ≤ leftOver J X Y)
    (ac : (leftOver J X Y).IsAcyclic) (ass : Assignment (leftOver J X Y) z)
    (lim : (removals J X Y).length ≤ 2*graphNullity H.coe) (steps : j + Y.length < 2*w.g)
    (log : PairedLog J (blk w B A H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (Moments.times B A H hn hc) P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) j z zi) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.omitted = (removals J X Y).toFinset ∧
        c.π.middle = p.map (embedEdge J) ∧ c.z = shiftBase J z o ∧ c.π.outside.length = j ∧
        covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧ LocalLock c J := by
  subst Y p
  let M₀ := blk w B A H hn hc i
  let F := leftOver J X []
  let z' := shiftBase J z o
  let L := gauge F M₀ z' (fun _ => 0) (fun _ => 0)
  obtain ⟨η,h⟩ := seed_end a₁ s F
  have asg := (center_root h.split.connected log.interior ass o).1
  have b : Basis L F M₀ z' (fun _ => 0) (fun _ => 0) :=
    basis ac asg sub a₁.limits.mt _ _
  obtain ⟨π,u,lk⟩ := Replay.center_write h log ass b.rooted b.toDirected
    (direct w B A k i H F hn hc) (by simpa using steps)
  let c : Order H := ⟨π,M₀,z'⟩
  have eq : c.π.omitted = (removals J X []).toFinset := by
    change covered π.outside ∪ π.core = _
    rw [u.out,u.inn,removals,List.toFinset_append]
    rfl
  have f : c.forest = F := forest_eq _ eq
  have cnt : (removals J X []).length ≤ 2*w.g :=
    lim.trans (Nat.mul_le_mul_left _ a₁.limits.rank.le)
  have lens : c.π.count ≤ 2*w.g := by
    change π.outside.length + π.inside.length ≤ _
    rw [u.pos]
    exact (Nat.add_le_add_left u.len j).trans steps.le
  have good := Coordinates.Range.Order.sound w c ac asg sub a₁.limits.mt rfl eq
    (PairedLog.inc h log s.pr) cnt lens u.dis
  refine ⟨c,⟨good,rfl,?_⟩,eq,u.middle,rfl,u.pos,u.out,u.inn,?_⟩
  · constructor
    · unfold Order.blank; rw [f]; exact u.outer
    · unfold Order.blank; rw [f]; exact u.inner
  unfold LocalLock Order.blank
  rw [f]
  exact lk

end
end CoulombR12.Ordering
