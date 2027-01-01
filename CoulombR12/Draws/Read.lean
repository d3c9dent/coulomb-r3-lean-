import CoulombR12.Draws.Laws

/-! Measurability of all actual exclusion tests, including the recent non-isolated peak window. -/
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

lemma domain (v : Fixed e) (mt : Measurable t₀) :
    Known fun x => t₀ x ∈ Dates.domain A (e x) := by
  unfold Dates.domain
  rw [← s.len]
  exact (Known.le (s.read.initial_band v).neg mt).both (Known.le mt s.read.stop)

lemma point (v : Fixed e) (mt : Measurable t₀) (d : ℝ) :
    Known fun x => t₀ x ∈ Dates.failure F.base A d (e x) :=
  Known.lt ((s.read.number.pow_const (-1/2+d)).mul ((s.mass v).pow_const (-1/2:ℝ)))
    (s.read.caliper v mt)

lemma dStar (v : Fixed e) : Measurable fun x => ((e x).dStar A.Tbar).real univ := by
  rw [←s.len]; exact s.read.dprice v

lemma centred (v : Fixed e) : Known fun x => Dates.centred F.base A (e x) :=
  (s.isolated v A.ε).both ((Known.le (s.read.number.pow_const _) (s.height v)).both
    (Known.le (s.read.number.pow_const (-(1/10:ℝ))) (s.total v)))

lemma recent (v : Fixed e) (p : LocalTestParams) :
    Known fun x => Dates.recent F.base A p (e x) :=
  (s.isolated v A.ε).neg.both (Known.lt (s.read.number.pow_const _) (s.dStar v))

lemma loc (v : Fixed e) : Measurable fun x => Dates.location F.base A (e x) := by
  unfold Dates.location Dates.physical
  rw [←s.len]
  exact s.read.location_meas v A.ap

lemma near (v : Fixed e) (mt : Measurable t₀) :
    Known fun x => t₀ x ∈ Dates.neighbourhood F.base A (e x) :=
  (Known.le ((s.loc v).sub (s.read.number.pow_const _)) mt).both
    (Known.le mt ((s.loc v).add (s.read.number.pow_const _)))

lemma quantile (v : Fixed e) (p : ℝ) :
    Measurable fun x => edgeQ (e x) F.base.T A.Tbar A.A (P₀ x).t₁ p := by
  rw [←s.len]
  exact s.read.quant v A.ap _

lemma middle (v : Fixed e) (mt : Measurable t₀) :
    Known fun x => t₀ x ∈ Dates.middle F.base A (e x) :=
  (Known.le (s.quantile v _) mt).both (Known.le mt (s.quantile v _))

lemma weak (v : Fixed e) (p : LocalTestParams) : Known fun x => Dates.weak F.base A p (e x) :=
  ((s.isolated v A.ε).both (Known.lt (s.height v) (s.read.number.pow_const _))).either
    ((s.isolated v A.ε).neg.both (Known.le (s.dStar v) (s.read.number.pow_const _)))

lemma precise (v : Fixed e) (p : LocalTestParams) (pr : Prop) :
    Known fun x => Dates.precise F.base A p (e x) pr :=
  (s.centred v).both ((Known.const pr).either
    ((Known.lt (s.read.number.pow_const (7/10:ℝ)) (s.mass v)).either
      (Known.le (s.read.number.pow_const _) (s.theta v))))

lemma excluded (v : Fixed e) (mt : Measurable t₀) (p : LocalTestParams) (d : ℝ) :
    Known fun x => t₀ x ∈ Dates.excluded F.base A p d (e x) := by
  have z : Known fun x => t₀ x ∈ (∅ : Set ℝ) := Known.const False
  unfold Dates.excluded
  refine (((s.domain v mt).neg.either (s.point v mt d)).either ?_).either ?_
  · exact (s.centred v).branch (t:=t₀) (g:=fun x => (Dates.band (e x) ((P₀ x).N^d))ᶜ)
      (f:=fun _ => ∅) (s.band v mt (s.read.number.pow_const d)).neg z
  exact (s.recent v p).branch (t:=t₀)
    (g:=fun x => (Dates.neighbourhood F.base A (e x))ᶜ)
    (f:=fun _ => ∅) (s.near v mt).neg z

end Book

end
end CoulombR12.Draws
