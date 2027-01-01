import CoulombR12.Admission.Moves

/-! Measurable ordering and matching tests at a specified seed, including the one-cycle tie rule. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Admission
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {q₀ : Branch H}

variable {η v C : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}

open Specification (cycle_edge)
variable (len : a = A.Tbar)

include len in
lemma honors (a₀ : Specification.Route w H) :
    Known fun x => Ordering.Honors F.base A obs.hn (obs.hc x) a₀.q a₀.mode := by
  have s := Draws.book obs len
  simp only [Specification.Route.mode,Ordering.Honors]
  refine Known.some fun X => Known.some fun Y => ?_
  iterate 8 refine (Known.const _).both ?_
  refine (Known.const _).imp ((Known.const _).imp (Known.some fun e => ?_))
  refine (Known.const _).both ?_
  by_cases m : e ∈ cyclic a₀.J.coe
  · refine (Known.const _).both (Known.each fun j w => ?_)
    exact Known.le (s.total (fixed_edge obs.hn obs.hc (embedded (edges_iff.mpr (cycle_edge _ m)))))
      (s.total (fixed_edge obs.hn obs.hc (embedded (edges_iff.mpr (cycle_edge _ w)))))
  simp only [m,false_and]; exact Known.const _

def ready (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (ε η : ℝ) (k : ℕ) (a₀ : Specification.Route w H) (x : X₀) :=
  H ∈ Seeds.pool w F.base A ε D Z obs.hn (labels obs.hn (obs.hc x)) (graphOf a₀) ∧
  terminal w F.base A β η k (labels obs.hn (obs.hc x)) (graphOf a₀) ∧
  Extraction.Gap F.base A w (labels obs.hn (obs.hc x)) H a₀.i ∧
  Ordering.Result w F.base A k a₀.i obs.hn (obs.hc x) a₀.mode a₀.q ∧
  (∀ j ∈ H.edgeSet, Marks.marked F.base A.ψ (labels obs.hn (obs.hc x) j) ↔ j ∈ a₀.F) ∧
  ∀ j ∈ a₀.q.order.forest.edgeSet, j ∉ a₀.q.order.R.edgeSet →
    (Moments.matched F.base A (Scales.params w a₀.i)
      (edge H obs.hn (obs.hc x) j) ↔ j ∈ a₀.S)

include len in
theorem ready_known (a₀ : Specification.Route w H) (ε η : ℝ) (k : ℕ) :
    Known (ready obs ε η k a₀) := by
  have s := Draws.book obs len
  unfold ready
  refine (s.pool obs.hn obs.hc w ε D Z (graphOf a₀) H (Extraction.specified w n)).both ?_
  refine (terminal_known (obs:=obs) len _ η k).both ?_
  refine (s.gap obs.hn obs.hc w H a₀.i).both ?_
  refine (s.resultB (hn:=obs.hn) (c:=obs.hc) a₀.q a₀.sound k a₀.i a₀.mode
    (honors (obs:=obs) len a₀)).both ?_
  refine (Known.each fun j m =>
    (s.mark (fixed_edge obs.hn obs.hc m) A.ψ).iff (Known.const _)).both ?_
  refine Known.each fun j m => (Known.const _).imp ?_
  exact (s.matchesB (hn:=obs.hn) (c:=obs.hc)
    (edgeSet_mono (a₀.sub.trans a₀.span) m) _).iff (Known.const _)

end
end CoulombR12.Admission
