import CoulombR12.Draws.Read

/-! Joint measurability of original admissible dates for every fixed request. -/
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

lemma choices (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0)
    (w : Coordinates.Range) {j : Sym2 (Fin n)} (m : j ∈ H.edgeSet)
    (mt : Measurable t₀) (k : ℕ) (d M : ℝ) (J : Pins.Request n)
    (z : j ∈ J.prescribed → MeasurableSet (J.target j)) :
    Known fun x => t₀ x ∈ Dates.choices F.base A w (labels hn (c x)) H k d M J j := by
  let e x := labels hn (c x) j
  have u : Fixed e := fixed_edge hn c m
  have b : Known fun x => t₀ x ∈ (univ : Set ℝ) := Known.const True
  have a := s.band u mt (measurable_const (a:=M))
  have f : Known fun x => t₀ x ∈ Dates.pass F.base A d M (e x) :=
    (a.both (s.domain u mt)).both (s.point u mt d).neg
  have y := (s.block u w J.slot).branch (t:=t₀) (g:=fun _ => {0})
    (f:=fun x => Dates.pass F.base A d M (e x)) (mt (measurableSet_singleton _)) f
  let sy (x : X) := Dates.governed F.base A w.p (labels hn (c x)) H k J j
  have v : Known sy := (Known.const _).both ((Known.const _).both (s.weak u w.p))
  have p : Known fun x => t₀ x ∈ Dates.window F.base A w.p M (e x)
      (j ∈ J.prescribed) (sy x) (J.target j) := by
    refine Known.both ?_ ((s.precise u w.p _).branch (t:=t₀)
      (g:=fun x => Dates.band (e x) M) (f:=fun _ => univ) a b)
    by_cases pr : j ∈ J.prescribed
    · simp only [ite_eq_left pr]
      exact mt (z pr)
    simp only [ite_eq_right pr]
    exact v.branch (t:=t₀) (g:=fun x => Dates.middle F.base A (e x))
      (f:=fun _ => univ) (s.middle u mt) b
  exact (s.mark u A.ψ).branch (t:=t₀)
    (g:=fun x => if Extraction.block F.base A w J.slot (e x) then {0}
      else Dates.pass F.base A d M (e x))
    (f:=fun x => Dates.allowed F.base A w.p d M (e x) (j ∈ J.prescribed) (sy x) (J.target j))
    y (p.both (s.excluded u mt w.p d).neg)

lemma admitted (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0)
    (w : Coordinates.Range) (H : Full n) {t : X → Pins.Times n} (mt : Measurable t)
    (k b : ℕ) (d M Z : ℝ) (J : Pins.Request n)
    (z : ∀ j ∈ H.edgeSet, j ∈ J.prescribed → MeasurableSet (J.target j)) :
    Known fun x => t x ∈ Dates.admitted F.base A w (labels hn (c x)) H k b d M Z J hn := by
  unfold Dates.admitted Extraction.accepted
  simp only [mem_ofPred_eq]
  refine Known.both (Known.each ?_) (mt (Pins.accurate_meas H F.base.hT _ _ _))
  exact fun j m => s.choices hn c w m ((measurable_pi_apply j).comp mt) k d M J (z j m)

end Book

end
end CoulombR12.Draws
