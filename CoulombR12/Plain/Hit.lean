import CoulombR12.Plain.Short

/-! A witness on the projected time space keeps the original dates and both actual hard graphs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Plain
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


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}


def weakSet (B : VlasovBackground) (A : Graph.Settings) (a₀ : Ticket w g H)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Finset.univ.filter fun j : Ed a₀.q =>
    tagged a₀.F a₀.q j ∨ Graph.enlarged B A (edge H hn hc j.val) P.t₁

structure Hit (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ : ℝ) (k b m₁ M₀ : ℕ)
    (a₀ : Ticket w g H) (S : Finset (Ed a₀.q)) (J₂ J₃ : SimpleGraph H.verts)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Pins.Times n) : Prop where
  compat : Compatible w F.base A k hn hc a₀
  sample : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc
  req : Dates.Valid F.base A w (labels hn hc) H b a₀.request
  date : t ∈ Dates.admitted F.base A w (labels hn hc) H k b d M Z a₀.request hn
  cyclic : Dense w F.base A H hn hc
  stop : ∃ x : Free n, Monitor.Stopped F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) hn hc x ∧
    ∀ i, x.val i ∈ Initial.inner F S₀ n
  fans : Fan.AllPrefixes F A w.C (monitor F S₀ c₀ d₁ D₁ m₁ n) M₀ (history P 0)
  weak : S = weakSet F.base A a₀ hn hc
  full : J₂ = graph Primitive.full σ A P H
  reduced : J₃ = graph Primitive.reduced σ A P H

def event (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ : ℝ) (k b m₁ M₀ : ℕ)
    (a₀ : Ticket w g H) (S : Finset (Ed a₀.q)) (J₂ J₃ : SimpleGraph H.verts)
    (P : GroupSystem n) (v : Times a₀.q) :=
  ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Pins.Times n),
    project a₀.q t = v ∧ Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ hn hc t

variable (h : Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ hn hc t)
include h

theorem Hit.real : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q .plain false
    (project a₀.q t) 0 a₀.F a₀.S P :=
  realization h.compat h.sample h.req h.date

lemma Hit.time (j : Ed a₀.q) : -A.Tbar ≤ project a₀.q t j := by
  have u := mem_label a₀.span j
  by_cases z : Extraction.block F.base A w a₀.request.slot (labels hn hc (label a₀.q j))
  · change -A.Tbar ≤ t (label a₀.q j)
    rw [Dates.anchor h.date u z]; exact neg_nonpos.mpr A.tp.le
  exact le_trans (neg_le_neg (min_le_left ..)) (Dates.reading h.sample.data h.date u z).time.1

lemma Hit.cover : Stamped.Covers a₀.q a₀.F ∅ S := by
  intro j e; rw [h.weak]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl e⟩)

lemma Hit.paid : Measured.Band A M a₀.q a₀.F (project a₀.q t) hn hc :=
  Measured.restrict_band h.real rfl h.date (fun _ _ _ => rfl)

end
end CoulombR12.Plain
