import CoulombR12.Draws.Graph

/-! Borel dependence of the stopped graph law and the conditioned drawing law. -/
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

omit s in
lemma measure_ite {p : Prop} [Decidable p] (μ ν : Measure ℝ) (E : Set ℝ) :
    (if p then μ else ν) E = if p then μ E else ν E := by split <;> rfl

lemma raw (v : Fixed e) {E₀ : X → Set ℝ}
    (m : MeasurableSet {z : X × ℝ | z.2 ∈ E₀ z.1}) :
    Measurable fun x => Dates.physical F.base A (e x) (E₀ x) := by
  have a := (s.pulse v m).ennreal_ofReal
  have p (x) : IsFiniteMeasure (Dates.physical F.base A (e x)) :=
    ((s.setup x).omega F.base A _).finite
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using a

lemma law (v : Fixed e) : Family fun x => Graph.law F.base A (e x) (P₀ x).t₁ := by
  intro E m
  have a : Measurable fun x => Dates.physical F.base A (e x) (E ∩ Iic (P₀ x).t₁) :=
    s.raw v (E₀:=fun x => E ∩ Iic (P₀ x).t₁)
      ((measurable_snd m).inter (measurableSet_le measurable_snd (s.read.stop.comp measurable_fst)))
  have g := (s.raised v).div (s.real v)
  have b := ((s.budget v A.ψ).div_const F.base.T).ennreal_ofReal
  unfold Graph.law Graph.uniform
  simp only [measure_ite,smul_apply,smul_eq_mul,Measure.restrict_apply m]
  exact Measurable.ite (s.mark v A.ψ) (b.mul measurable_const) (g.ennreal_ofReal.mul a)

lemma block (v : Fixed e) (w : Coordinates.Range) (i : ℕ) :
    Known fun x => Extraction.block F.base A w i (e x) :=
  (s.mark v A.ψ).both (Known.le (s.height v) (s.read.number.pow_const _))

lemma prescribed (v : Fixed e) (M : ℝ) :
    Family fun x => timeLaw29 (Dates.physical F.base A (e x)) (Dates.band (e x) M) := by
  intro E m
  have g : MeasurableSet {z : X × ℝ | z.2 ∈ Dates.band (e z.1) M} :=
    (s.along Prod.fst measurable_fst).band (v.pull Prod.fst) measurable_snd measurable_const
  have a := s.raw v (E₀:=fun x => Dates.band (e x) M) g
  have b := s.raw v (E₀:=fun x => Dates.band (e x) M ∩ E) (g.inter (measurable_snd m))
  unfold timeLaw29
  simp only [measure_ite,ProbabilityTheory.cond_apply' m]
  exact Measurable.ite (measurableSet_eq_fun a measurable_const) measurable_const (a.inv.mul b)

lemma fresh (v : Fixed e) (w : Coordinates.Range) (i : ℕ) (M : ℝ) :
    Family fun x => Dates.fresh F.base A w i M (e x) := by
  intro E m
  unfold Dates.fresh
  simp only [measure_ite,smul_apply,smul_eq_mul]
  exact Measurable.ite (s.mark v A.ψ)
    ((s.budget v A.ψ).ennreal_ofReal.mul (Measurable.ite (s.block v w i) measurable_const
      (s.prescribed v M E m))) (s.law v E m)

end Book

end
end CoulombR12.Draws
