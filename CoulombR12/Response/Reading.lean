import CoulombR12.Response.Sample

/-! Every measurement is in range. A non-paired forest edge is allowed even when marked. -/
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
namespace Record
variable (u : Record w B A M K d Z k b r hn hc q t ρ U Y o)
include u

theorem index : r ≤ w.g := by
  obtain ⟨J,_,_,rfl,_,req,_⟩ := u.time.dates
  exact req.index

theorem tracks : Pins.Tracks H B.T t (w.variation Z k b) := by
  exact u.time.variation

theorem times (s : Dates.Ready cal A w.p Λ d M P) (j) (h : j ∈ H.edgeSet) : t j ≤ P.t₁ := by
  obtain ⟨J,τ,_,_,_,_,_,v,_,_,look⟩ := u.time.dates
  rcases look j h with l|l|l
  · rw [l]
    by_cases a : Extraction.block B A w J.slot (labels hn hc j)
    · rw [Dates.anchor v h a]
      exact s.date.le
    exact (Dates.reading s v h a).time.2
  · rw [l]
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) s.date.le
  exact l.2

theorem anchors (s : Dates.Ready cal A w.p Λ d M P) (j : H.verts) (hj : q.z j = j) :
    q.anchors t ρ j ∈ Icc 0 P.t₁ :=
  u.gen.record.range u.gen.sound s.date.le (u.times s) u.roots j hj

theorem sheet (l : Moments.Lane cal A w Λ d M r P) (kp : 1 ≤ K) :
    Moments.Sheet B A w r k d M K H hn hc q.paths t := by
  obtain ⟨J,τ,_,i,m,v,w',a,eq,_⟩ := u.time.dates
  have h := Moments.sheet l kp i v w' a
  rw [m] at h
  constructor
  · intro j q₀ e off
    rw [eq e]
    exact h.eligible j q₀ e off
  intro j q₀ loop e off
  rw [eq e]
  exact h.path j q₀ loop e off

theorem allowed (l : Moments.Lane cal A w Λ d M r P)
    (e : Sym2 H.verts) (h : e ∈ q.forest.edgeSet) (out : e ∉ q.R.edgeSet) :
    Moments.ForestDate B A w r d M (edge H hn hc e) (t (embedEdge H e)) := by
  have mem := edgeSet_mono (show q.forest ≤ H.coe from deleteEdges_le _) h
  obtain ⟨J,τ,_,i,_,req,_,a,_,eq,_⟩ := u.time.dates
  rcases eq e h with y|y
  case inr => exact Or.inr y
  left
  rw [y]
  refine l.by_choice i req a (embedded (edges_iff.mpr mem)) ?_
  rw [i]
  intro m
  apply out
  rw [u.gen.pairs]
  exact Pruning.mem_pairs.mpr ⟨mem,m⟩

end Record

end
end CoulombR12.Response
