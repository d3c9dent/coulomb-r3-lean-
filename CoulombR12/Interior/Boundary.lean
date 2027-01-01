import CoulombR12.Interior.Section

/-! Growth stops all large crossing weights, including when the tested vertex is paired. -/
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

include r₁ in
theorem leaving (tiny : w.p.nu < A.ψ/10^8) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (i : x ∈ a₀.J.verts) (j : y ∉ a₀.J.verts) (adj : H.coe.Adj x y) :
    Ordering.cost F.base A H hn hc s(x,y) ≤ P.N^Cuts.exponent A := by
  obtain ⟨_,_,_,u,_,p,_⟩ := r₁
  have g : Ordering.SeedInfo w F.base A β k hn hc a₀.J a₀.cut := p
  obtain ⟨I,η,ep,done⟩ := g.done
  have t := Reduction.Blocks.transfer_seed a₀.J w.ha done
  have m : η ≤ Cuts.exponent A := by
    unfold Cuts.exponent
    linarith only [ep,tiny,A.pp]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le u.data.jump.one m)
  by_contra! h
  have off : s(x,y) ∉ a₀.J.edgeSet := fun e => j
    (a₀.J.edge_vert (show a₀.J.Adj x y from e).symm)
  exact t.2.1 _ (.inl ⟨x,i,y,adj,off,h,rfl⟩)

def Closed (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (V : Set H.verts) :=
  ∀ x ∈ V, ∀ y ∉ V, a₀.q.order.forest.Adj x y →
    Ordering.cost F.base A H hn hc s(x,y) ≤ P.N^Cuts.exponent A

include r₁ in
lemma closed_full (tiny : w.p.nu < A.ψ/10^8) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Closed F A a₀ hn hc a₀.J.verts :=
  fun _ i _ j e => leaving r₁ tiny hn hc i j (a₀.span (a₀.sub e))

include r₁ in
lemma closed_part (reg : ExteriorBounds.Regime w cal A)
    (tiny : w.p.nu < A.ψ/10^8) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    {tags : Set (Sym2 H.verts)} (pr : Priority a₀.q.tree root x y tags ∅)
    (h : ∀ e ∈ tags, embedEdge H e ∈ a₀.F ∧ e ∈ a₀.q.tree.edgeSet) :
    Closed F A a₀ hn hc (Successive.left a₀.q.tree root tags ∅ ∩ a₀.J.verts) := by
  intro p i q off f
  by_cases e : q ∈ a₀.J.verts
  · obtain ⟨_,_,_,u,_⟩ := r₁.pay
    have s : Successive.Marked F.base A H hn hc tags :=
      fun j m => (r₁.tags hn hc ⟨j,(h j m).2⟩).mp (h j m).1
    exact Successive.boundary_cost u reg pr s (fun _ h => h.elim)
      i.1 (fun k => off ⟨k,e⟩) (a₀.sub f)
  exact leaving r₁ tiny hn hc i.2 e (a₀.span (a₀.sub f))

end
end CoulombR12.Interior
