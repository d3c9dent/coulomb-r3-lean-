import CoulombR12.Interior.Fixed

/-! A local restriction gives a common record and controls every retained translation. -/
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

def Agreed (a₀ : Specification.Route w H) (V : Set H.verts) (v₁ v₂ : Times a₀.q)
    (y₁ y₂ : Phases (Ed a₀.q) × PhasePoint) :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ e : a₀.q.tree.Adj x y,
    let j : Ed a₀.q := ⟨s(x,y),e⟩
    v₁ j = v₂ j ∧ y₁.1 j = y₂.1 j

variable (sub : V ⊆ a₀.J.verts) (seen : Agreed a₀ V v₁ v₂ y₁ y₂)

include seen in
lemma date (hx : x ∈ V) (hy : y ∈ V) :
    putTimes a₀.q v₁ s(x.val,y.val) = putTimes a₀.q v₂ s(x.val,y.val) := by
  by_cases h : a₀.q.tree.Adj x y
  · let j : Ed a₀.q := ⟨s(x,y),h⟩
    change putTimes a₀.q v₁ (label a₀.q j) = putTimes a₀.q v₂ (label a₀.q j)
    rw [put_eq,put_eq]
    exact (seen x hx y hy h).1
  have out : s(x.val,y.val) ∉ Set.range (label a₀.q) := by
    rintro ⟨j,e⟩
    have eq : j.val = s(x,y) := Successive.names _ e
    exact h (eq ▸ j.property : s(x,y) ∈ a₀.q.tree.edgeSet)
  exact (put_out v₁ _ out).trans (put_out v₂ _ out).symm

include r₁ r₂ pr mv sub seen in
theorem together :
    Restore.Together a₀.q.order a₀.i (putTimes a₀.q v₁) (putTimes a₀.q v₂) 0 0
      a₀.F a₀.S V :=
  ⟨fun _ i _ j _ => date seen i j,fun _ i _ j m => block r₁ r₂ pr mv (sub i) (sub j) m⟩

include r₀ r₁ r₂ pr mv a₁ a₂ in
lemma translate (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts)
    (e : a₀.q.tree.Adj x y)
    (same : let j : Ed a₀.q := ⟨s(x,y),e⟩
            v₁ j = v₂ j ∧ y₁.1 j = y₂.1 j) :
    let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
    let s := activeTime c x y
    s ∈ common P Q ∧ distE P Q x y s ≤ 8*boxScaleP0 n v ∧
    (c.forest.Adj x y → dy P Q x y s = 0 ∧ dw P Q x y s = 0) :=
  fixed r₁ r₂ pr mv a₁ a₂ r₀.regular.reg.bar (fun _ m => (Set.notMem_empty _ m).elim)
    ⟨s(x,y),e⟩ ((Chords.inside_mem _).mpr (a₀.held.internal hx hy e)) rfl same.1 same.2

end
end CoulombR12.Interior
