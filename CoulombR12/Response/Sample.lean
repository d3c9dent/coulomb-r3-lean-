import CoulombR12.Response.Shape
import CoulombR12.Insertion.Incident
import CoulombR3.Section3.CoordinatesInjective

/-! A sample is a stopped physical orbit in the launch set with a selected graph. No common stopping date is imposed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

structure Sample (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  actual : ∃ (z : Monitor.Targets) (x : Free n),
    Monitor.Entry F w A β x.val ∧ Monitor.Stopped F w A D Z Λ z hn hc x
  data : Dates.Ready cal₀ A w.p Λ d M P
  chosen : Extraction.selected w F.base A ε D Z P.t₁ hn (labels hn hc) H

namespace Sample
variable (u : Sample F w cal₀ A Λ β d M ε D Z H hn hc)
include u

theorem physical : Orbit.Physical P := by
  obtain ⟨_,_,_,g⟩ := u.actual
  exact g.orbit.physical

theorem tests (r : ℕ) (hi : r ≤ w.g) :
    NoStrictPhysicalLocalTests P (Scales.params w r) F.base.T A.Tbar A.A := by
  obtain ⟨_,_,_,g⟩ := u.actual
  exact g.local_end r (by omega)

theorem result (ts : Pruning.Tests w β k) (hi : r ≤ w.g)
    (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (small : Pruning.SmallTrees w D Z k n)
    (room : Scales.maximum w ≤ min A.κ (10*A.a)) (tiny : w.p.nu < A.ψ/10^8)
    (ok : Ordering.Permit w F.base A β k hn hc m) :
    ∃ q, Ordering.Result w F.base A k r hn hc m q := by
  obtain ⟨_,_,v,g⟩ := u.actual
  exact (Ordering.assets ts hi v g delta term small (Ordering.room_nn w room) tiny u.chosen).result m ok

end Sample

/-- Synchronized paths retain the selected dates. A free measurement off those paths
requires a small full mass and exclusion from the angular matching. A
value of −2 labels an unused entry in the projection onto the restored tree. -/
structure Readings (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (M K d Z : ℝ) (k b r : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (q : Order H)
    (t : Pins.Times n) : Prop where
  variation : Pins.Tracks H B.T t (w.variation Z k b)
  dates : ∃ (J : Pins.Request n) (t₀ : Pins.Times n) (b₀ : ℕ), J.slot = r ∧ J.sync = q.paths ∧
    Dates.Valid B A w (labels hn hc) H b₀ J ∧
    Moments.Compatible B A w K (labels hn hc) H k J ∧
    t₀ ∈ Dates.admitted B A w (labels hn hc) H k b₀ d M Z J hn ∧
    EqOn t t₀ q.paths ∧
    (∀ e ∈ q.forest.edgeSet, t (embedEdge H e) = t₀ (embedEdge H e) ∨
      Moments.ExtraDate B A w r (edge H hn hc e) (t (embedEdge H e))) ∧
    (∀ j ∈ H.edgeSet, t j = t₀ j ∨ t j = -2 ∨ t j ∈ Dates.domain A (labels hn hc j))

theorem readings (hi : J.slot = r) (sync : J.sync = q.paths)
    (req : Dates.Valid B A w (labels hn hc) H b J)
    (compat : Moments.Compatible B A w K (labels hn hc) H k J)
    (ht : t ∈ Dates.admitted B A w (labels hn hc) H k b d M Z J hn) :
    Readings w B A M K d Z k b r hn hc q t :=
  ⟨ht.2.2,J,t,b,hi,sync,req,compat,ht,fun _ _ => rfl,fun _ _ => Or.inl rfl,fun _ _ => Or.inl rfl⟩

structure Record (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (M K d Z : ℝ) (k b r : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (q : Order H)
    (t : Pins.Times n) (ρ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts))
    (o : Bool) : Prop where
  gen : Ordering.Generated w B A k r hn hc q
  dist : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ U
  main : ∀ e ∈ q.forest.edgeSet, e ∉ q.R.edgeSet →
    (Moments.matched B A (Scales.params w r) (edge H hn hc e) ↔ e ∈ Y)
  time : Readings w B A M K d Z k b r hn hc q t
  roots : ∀ j, q.z j = j → ρ j ∈ Icc 0 P.t₁
  extra : Insertion.Chosen B A w H q.π hn hc o

end
end CoulombR12.Response
