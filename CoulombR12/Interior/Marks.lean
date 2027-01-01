import CoulombR12.Interior.Initialize

/-! The projected marked coordinates are ordered from the tested label. -/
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
variable (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
open Successive (atEdge datum_eq clock_range uncast reorient reading)
variable (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)}
open Reduction.Blocks (embedEdge)

def marks (a₀ : Specification.Route w H) :=
  (Seeds.internal a₀).filter (tagged a₀.F a₀.q)

def links (a₀ : Specification.Route w H) (S : Finset (Ed a₀.q)) :=
  Successive.list a₀.q a₀.F S

structure Opened (a₀ : Specification.Route w H) (γ : Orientation a₀.q) (root : H.verts)
    (S : Finset (Ed a₀.q)) (j : Ed a₀.q) : Prop where
  inside : root ∈ a₀.J.verts
  away : Away γ root
  sub : S ⊆ marks a₀
  now : j ∈ S
  rank : ∀ i ∈ S, Successive.rank γ root a₀.F j ≤ Successive.rank γ root a₀.F i

variable (step : Opened a₀ γ root S j)
include step

lemma current : j ∈ Seeds.internal a₀ ∧ tagged a₀.F a₀.q j :=
  Finset.mem_filter.mp (step.sub step.now)

lemma priority (ne : γ.father j ≠ root) :
    Priority a₀.q.tree root (γ.father j) (γ.child j) (links a₀ S) ∅ := by
  refine ⟨a₀.tree,a₀.span,Successive.down step.away j,ne,
    ⟨j,step.now,(γ.names j).trans Sym2.eq_swap,(current step).2⟩,?_⟩
  have rank : ∀ i ∈ (↑S : Set (Ed a₀.q)), Successive.rank γ root a₀.F j ≤
      Successive.rank γ root a₀.F i := step.rank
  intro x y m h
  exact Successive.ordered step.away rank m (Or.inl (h.resolve_right (fun t => t.elim)))

def Frozen (a₀ : Specification.Route w H) (S : Finset (Ed a₀.q))
    (v₁ v₂ : Times a₀.q) (y₁ y₂ : Phases (Ed a₀.q) × PhasePoint) :=
  ∀ j ∈ Seeds.internal a₀, j ∉ S → (v₁ j,y₁.1 j) = (v₂ j,y₂.1 j)

variable (fr : Frozen a₀ S v₁ v₂ y₁ y₂)

include fr in
lemma moved : Moved a₀ v₁ v₂ := by
  intro i m ne
  have h : i ∈ S := by_contra fun a => ne (congrArg Prod.fst (fr i m a))
  exact (Finset.mem_filter.mp (step.sub h)).2

include fr in
lemma pinned (x y : H.verts) (ix : x ∈ a₀.J.verts) (iy : y ∈ a₀.J.verts)
    (e : a₀.q.tree.Adj x y) (off : s(x,y) ∉ links a₀ S ∪ ∅) :
    let j : Ed a₀.q := ⟨s(x,y),e⟩
    v₁ j = v₂ j ∧ y₁.1 j = y₂.1 j := by
  let j : Ed a₀.q := ⟨s(x,y),e⟩
  refine Prod.mk.inj (fr j ((Chords.inside_mem _).mpr (a₀.held.internal ix iy e)) ?_)
  exact fun h => off (Or.inl ⟨j,h,rfl,(Finset.mem_filter.mp (step.sub h)).2⟩)

end
end CoulombR12.Interior
