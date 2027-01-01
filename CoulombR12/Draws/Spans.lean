import CoulombR12.Draws.Pool
import CoulombR12.Draws.Read

/-! The order test on every candidate synchronized chord is Borel, with the marked quantiles included. -/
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

lemma spanB (l : loopSet H.coe E₀) (z : E₀.Nonempty) :
    Measurable fun x => cycleSpan (Moments.times F.base A H hn (c x)) E₀ z := by
  have m (i) (u : i ∈ E₀) (v : ℝ) :
      Measurable fun x => Moments.times F.base A H hn (c x) i v :=
    by
      have z := fixed_edge hn c (embedded (edges_iff.mpr (loop_in l u)))
      exact Measurable.ite (s.mark z A.ψ) measurable_const (s.quantile z v)
  unfold cycleSpan cycleRight cycleLeft
  apply Measurable.sub
  · apply measurable_of_Iic
    intro a
    exact (Known.each fun i u => Known.le (m i u (3/4)) (measurable_const (a:=a))).congr
      (l:=fun x => cycleRight (Moments.times F.base A H hn (c x)) E₀ z ≤ a)
      (fun _ => (Finset.sup'_le_iff z _).symm)
  apply measurable_of_Ici
  intro a
  exact (Known.each fun i u => Known.le (measurable_const (a:=a)) (m i u (1/4))).congr
    (l:=fun x => a ≤ cycleLeft (Moments.times F.base A H hn (c x)) E₀ z)
    (fun _ => (Finset.le_inf'_iff z _).symm)

lemma chordB (v : ℝ) (E₀ : Finset (Sym2 H.verts)) (j' : Sym2 H.verts) :
    Known fun x => Moments.Chord F.base A v H hn (c x) E₀ j' := by
  by_cases a : j' ∈ E₀
  case neg => exact (Known.const False).congr fun _ => (iff_false_intro (fun b => a b.mem)).symm
  by_cases l : loopSet H.coe E₀
  case neg => exact (Known.const False).congr fun _ => (iff_false_intro (fun b => l b.loop)).symm
  have m (i) (u : i ∈ E₀) : Measurable fun x => Ordering.cost F.base A H hn (c x) i :=
    s.total (fixed_edge hn c (embedded (edges_iff.mpr (loop_in l u))))
  have heavy := Known.lt (s.read.number.pow_const (-v)) (m j' a)
  have least : Known fun x => ∀ i ∈ E₀, i ≠ j' →
      Ordering.cost F.base A H hn (c x) j' ≤ Ordering.cost F.base A H hn (c x) i :=
    Known.each fun i u => (Known.const _).imp (Known.le (m j' a) (m i u))
  have span := Known.le ((s.spanB (c:=c) (hn:=hn) l ⟨_,a⟩).mul (m j' a)) (s.read.number.pow_const (-2*v))
  exact (heavy.both (least.both span)).congr fun _ =>
    ⟨fun t => ⟨a,l,t.1,t.2.1,t.2.2⟩,fun t => ⟨t.heavy,t.least,t.span⟩⟩

lemma rateB (J₄ : SimpleGraph H.verts) (k i j : ℕ) (e : Sym2 H.verts) :
    Known fun x => (Ordering.price w F.base A k i H J₄ hn (c x)).chord j e :=
  Known.some fun E₀ => (s.chordB _ E₀ e).both (Known.const _)

end Book

end
end CoulombR12.Draws
