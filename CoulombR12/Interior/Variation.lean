import CoulombR12.Interior.Path

/-! Local invariance of root times even when all exterior clocks change. -/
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

def Moved (a₀ : Specification.Route w H) (v₁ v₂ : Times a₀.q) :=
  ∀ j ∈ Seeds.internal a₀, v₁ j ≠ v₂ j → tagged a₀.F a₀.q j

variable (mv : Moved a₀ v₁ v₂)
include r₁ r₂ mv

lemma variation (e : Sym2 H.verts) (a : e ∈ a₀.q.order.forest.edgeSet)
    (b : e ∈ a₀.J.edgeSet)
    (h : putTimes a₀.q v₁ (Reduction.Blocks.embedEdge H e) ≠
      putTimes a₀.q v₂ (Reduction.Blocks.embedEdge H e)) :
    Successive.Singletons a₀.q.order.R e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let j : Ed a₀.q := ⟨s(x,y),edgeSet_mono a₀.sub a⟩
    have e : a₀.q.tree.Adj x y := j.property
    have ne : v₁ j ≠ v₂ j := by
      change putTimes a₀.q v₁ (label a₀.q j) ≠ putTimes a₀.q v₂ (label a₀.q j) at h
      rwa [put_eq,put_eq] at h
    have tag : s(x.val,y.val) ∈ a₀.F := mv j ((Chords.inside_mem j).mpr b) ne
    have sep : ¬a₀.q.order.R.Adj x y := fun f => ne ((r₁.atom j f).trans (r₂.atom j f).symm)
    intro v m
    rcases Sym2.mem_iff.mp m with rfl|rfl
    · exact Successive.singleton_endpoint r₁ e.symm (by rwa [Sym2.eq_swap]) (fun z => sep z.symm)
    exact Successive.singleton_endpoint r₁ e tag sep

include pr in
lemma home (hx : x ∈ a₀.J.verts) (f : a₀.q.order.z x = x) :
    (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S).L.anchor x =
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S).L.anchor x := by
  have r := r₁.pay.1.tree
  have r' := r₂.pay.1.tree
  obtain ⟨_,_,_,_,g⟩ := r₁.pay
  rw [Layout.anchor,Layout.anchor,r.root_time (r.root_iff.mpr f),r'.root_time (r'.root_iff.mpr f)]
  apply congrArg (fun y : ℝ => max y 0)
  change a₀.q.order.anchors (putTimes a₀.q v₁) 0 x =
    a₀.q.order.anchors (putTimes a₀.q v₂) 0 x
  unfold Order.anchors setRoot
  cases eq : lock a₀.q.order.blank a₀.q.order.R a₀.q.order.moves x with
  | none => rfl
  | some e =>
    have z : putTimes a₀.q v₁ (Reduction.Blocks.embedEdge H e) =
        putTimes a₀.q v₂ (Reduction.Blocks.embedEdge H e) := by
      by_contra p
      have b := a₀.lock.2.2 _ hx _ eq
      obtain ⟨x,y,rfl,j⟩ := g.gen.record.full.edge eq
      exact Successive.forbidden pr g.gen eq (variation r₁ r₂ mv s(x,y) (a₀.sound.blank.adj j) b p)
    exact congrArg pin z

end
end CoulombR12.Interior
