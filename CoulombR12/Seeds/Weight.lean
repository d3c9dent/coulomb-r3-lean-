import CoulombR12.Seeds.Envelope
import CoulombR12.Seeds.Integral
import CoulombR3.Section3.SeedSeat

/-! A measurable normalization by exactly the internal weak-edge multiplier. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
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

def internal (a₀ : Specification.Route w H) := inside a₀.q a₀.J

def ratio (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (y : State n) :=
  if hy : y ∈ X₀ then totalPrice F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc ⟨y,hy⟩)
  else 1

lemma ratio_eq (x : X₀) : ratio obs a₀ x.val =
    totalPrice F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x) :=
  dite_eq_left x.property

lemma ratio_meas (len : a = A.Tbar) : Measurable (ratio obs a₀) := by
  have t := Draws.book obs len
  have h : Measurable fun x : X₀ =>
      totalPrice F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x) := by
    refine Finset.measurable_prod _ (fun j _ => ?_)
    have g := fixed_edge obs.hn obs.hc (mem_label a₀.span j)
    by_cases v : tagged a₀.F a₀.q j
    · simp only [weakPrice,ite_eq_left v]
      exact measurable_const
    simp only [weakPrice,ite_eq_right v]
    exact ((t.raised g).div (t.real g)).ennreal_ofReal
  exact h.dite (g:=fun _ => 1) measurable_const obs.meas

lemma ratio_fin (x : X₀) : ratio obs a₀ x.val ≠ ⊤ := by
  rw [ratio_eq,totalPrice]
  apply ENNReal.prod_ne_top
  intro j _
  unfold weakPrice; split
  · exact ENNReal.one_ne_top
  exact ENNReal.ofReal_ne_top

lemma ratio_pos (x : X₀) : 0 < ratio obs a₀ x.val := by
  rw [ratio_eq,totalPrice]
  have q := obs.first x
  refine zero_lt_one.trans_le (Finset.one_le_prod (fun j _ => ?_))
  unfold weakPrice; split
  · exact le_rfl
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (q.setup.toSetup.ratio_lb F.base A _ ⟨q.pos.le,le_rfl⟩)

def observe (p₂ : Seat a₀) :=
  picture a₀.turn a₀.origin p₂.use p₂.u a₀.i a₀.F a₀.S

def testValue (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (p₂ : Seat a₀) (h : Config (Ed a₀.q) → ℝ≥0∞) (z : State n × Times a₀.q) :=
  h (observe p₂ z) / ratio obs a₀ z.1

lemma value_meas (len : a = A.Tbar) (mh : Measurable h) : Measurable (testValue obs p₂ h) := by
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := obs.hn;omega)
  exact (mh.comp (picture_meas pn p₂.meas)).div ((ratio_meas len).comp measurable_fst)

end
end CoulombR12.Seeds
