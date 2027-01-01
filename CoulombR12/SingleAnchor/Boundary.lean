import CoulombR12.SingleAnchor.Relative
import CoulombR12.SingleAnchor.Ends

/-! Edges leaving the two endpoints are paid by the growth rule outside the chosen graph and sparsity inside. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related)
open Volume (paired tagged Realizes)
open Reduction.Blocks (embedEdge)
open FirstEquality (power)
attribute [local instance high] Replay.liveEq
variable {F : FlowData a σ} {cal₀ : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L₁ : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Measured.Ready F w cal₀ A Λ d M ε D Z v 2 k b n J₁)
    (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₂ 0 a₀.F a₀.S Q)
    (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
variable (lim : Limit F w cal₀ A Λ d M ε D Z v χ n)
open Seeds (graphOf internal)
variable {ρ : ℝ} (name : j.val = s(x,y)) (mem : j ∈ internal a₀)
    (sp : IntervalRemaining.Upper F A a₀ hn hc (label a₀.q j) χ)
    (sp' : IntervalRemaining.Upper F A a₀ hn hc' (label a₀.q j) χ)
    (cut : a₀.cut = none) (off : ¬Volume.paired a₀.q j)
    (ht : v₁ j = v₂ j) (hv : y₁.1 j = y₂.1 j)

include r₁ r₀ lim name mem sp in
lemma boundary (i : H.verts) (hi : i ∈ ({x,y} : Set H.verts))
    (l : H.verts) (hl : l ∉ ({x,y} : Set H.verts)) (e : a₀.q.order.forest.Adj i l) :
    Ordering.cost F.base A H hn hc s(i,l) ≤ P.N^χ := by
  have u := inside name mem hi
  by_cases m : l ∈ a₀.J.verts
  · have a := a₀.held.internal u m (a₀.sub e)
    have y₀ : s(i.val,l.val) ∈ (graphOf a₀).edgeSet := by
      rw [graphOf,SimpleGraph.Subgraph.edgeSet_map]
      exact ⟨s(i,l),a,rfl⟩
    have n₀ : s(i.val,l.val) ≠ label a₀.q j := by
      rw [label,name]
      change s(i.val,l.val) ≠ s(x.val,y.val)
      intro q
      apply hl
      rcases Sym2.eq_iff.mp q with h|h
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext h.2))
      exact Set.mem_insert_iff.mpr (.inl (Subtype.ext h.2))
    rw [r₁.physical_copy.size]
    exact sp.small _ y₀ n₀
  exact (Interior.leaving r₁ r₀.tiny hn hc u m (a₀.span (a₀.sub e))).trans
    (Real.rpow_le_rpow_of_exponent_le (r₁.physical_copy.size.symm ▸ r₀.limit.n₁) lim.base)

include name off ht hv in
lemma dates : Restore.Together a₀.q.order a₀.i (putTimes a₀.q v₁) (putTimes a₀.q v₂) 0 0
      a₀.F a₀.S ({x,y} : Set H.verts) :=
  ⟨fun _ i _ j _ => Interior.date (agreed name ht hv) i j,
    fun _ i _ j e => (apart_block name off _ i _ j e).elim⟩

end
end CoulombR12.SingleAnchor
