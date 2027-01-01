import CoulombR12.Draws.Orders
import CoulombR12.Draws.Dates

/-! The full R12 ticket, weak set and shell tests are Borel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


open FirstEquality (Paths Fixed Known fixed_edge fixed_label)
open Passages.Angles (centre impact duration angle)
open Passages.Individual (signal magnitude Isolated)
variable {X Y₁ : Type} [MeasurableSpace X] [MeasurableSpace Y₁]
    {P₀ : X → GroupSystem n} {e : (x : X) → LocalEdge (P₀ x)}
    {c₁ : ∀ x, (P₀ x).cls = fun _ => 0} {t₀ u₀ : X → ℝ}

open FirstEquality (clampAt clamp_mem clamp_on)
namespace Book
variable (s : Book F A P₀)
include s
open PinMoment (loop_in)
open Coordinates.Range (Given)
open FirstEquality.Surveyed (funds)
variable {c : ∀ x, (P₀ x).cls = fun _ => 0}
    {J₄ T₄ : SimpleGraph H.verts} {E₀ Z₀ : Finset (Sym2 H.verts)}
    {b₁ b₂ : ℕ} {l₁ : List (Move H.verts)} {y₀ : Move H.verts} {L₄ : Layout H.verts}
    {j' : Sym2 H.verts}

lemma weakSet (a₀ : Ticket w g H) (S : Finset (Ed a₀.q)) :
    Known fun x => S = Plain.weakSet F.base A a₀ hn (c x) := by
  have z (j : Ed a₀.q) : Known fun x =>
      j ∈ Plain.weakSet F.base A a₀ hn (c x) := by
    simp only [Plain.weakSet,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Known.const _).either (s.enlarged (fixed_edge hn c (mem_label a₀.span j)))
  exact (Known.all fun j => (Known.const (j ∈ S)).iff (z j)).congr fun _ => Finset.ext_iff.symm

lemma onShell (a₀ : Ticket w g H) (L : Volume.Shell a₀.q) :
    Known fun x => Volume.OnShell L a₀.F hn (c x) := by
  unfold Volume.OnShell
  refine Known.each fun j _ => ?_
  have m := fixed_edge hn c (mem_label a₀.span j)
  have v := s.read.scale_init m
  have r := s.height m
  exact ((Known.le measurable_const v).both (Known.le v measurable_const)).both
    ((Known.const _).imp ((Known.le measurable_const r).both (Known.le r measurable_const)))

lemma compat (a₀ : Ticket w g H) (k : ℕ) :
    Known fun x => Plain.Compatible w F.base A k hn (c x) a₀ := by
  have y := s.resultB (hn:=hn) (c:=c) a₀.q a₀.sound k a₀.i .plain (Known.const _)
  have d : Known fun x => ∀ j ∈ H.edgeSet, Marks.marked F.base A.ψ (labels hn (c x) j) ↔
      j ∈ a₀.F := Known.each fun _ m => (s.mark (fixed_edge hn c m) _).iff (Known.const _)
  have p : Known fun x => ∀ j ∈ a₀.q.order.forest.edgeSet, j ∉ a₀.q.order.R.edgeSet →
      (Moments.matched F.base A (Scales.params w a₀.i) (edge H hn (c x) j) ↔ j ∈ a₀.S) := by
    refine Known.each fun j m => (Known.const _).imp ?_
    exact (s.matchesB (c:=c) (hn:=hn) (edgeSet_mono a₀.span (edgeSet_mono a₀.sub m)) _).iff
      (Known.const _)
  have z := Known.const (X:=X) (Successive.Proper a₀.q.order ∧
    g = (chords a₀.q).card + (Anchors.marks a₀.q a₀.F).card)
  exact (y.both (z.both (d.both p))).congr fun _ =>
    ⟨fun ⟨r,⟨u,v⟩,t,l⟩ => ⟨r,u,t,l,v⟩,fun a => ⟨a.res,⟨a.proper,a.split⟩,a.dist,a.main⟩⟩

end Book

end
end CoulombR12.Draws
