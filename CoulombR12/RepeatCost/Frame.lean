import CoulombR12.RepeatCost.Build

/-! Quantitative hypotheses for the extension and the two internal allocations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatCost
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
    {F : FlowData a σ}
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
variable {p₂ : Seat a₀} 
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
open FirstEquality (power power_plus power_le)
open Interior (marks overhead)
open Admission (Sources extract origin witnesses Eligible Reaches Active trial valid domain)

open VelocityVolume (area)
open VelocityTest (keptSet)
open Admission (eligible domain_known ready request shift emptyBound)
open CoulombR3.Section2.Background
open Returns Exceptional
attribute [local irreducible] Density.move
variable {τ C₁ : ℝ} {i₀ j₀ u₀ : Fin n} {y₀ z₂ : H.verts}
    {l₀ l₁ : Ed a₀.q}

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (θ v η τ d : ℝ) : Prop where
  pos : 0 < θ
  vp : 0 < v
  dv : v ≤ 1/100
  tail : 0 < τ
  r : RepeatTree.Terms w A η d
  ordinary : RepeatVolume.Margin w A θ v
  marked : MarkCost.Margin w A v θ τ (RepeatTree.cost w) (3/10)

structure Frame (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ v C C₁ θ η τ : ℝ) (k b m₁ r M₀ : ℕ)
    (J₁ : Set PhasePoint)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) : Prop where
  terms : Terms w A θ v η τ d
  len : a = A.Tbar
  pay : Seeds.Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v 1 C 1 η k b m₁ r M₀ J₁ obs
  ready : Ready F w cal₀ A Λ d M ε D Z v 2 k (b+1) n (J₁ ∩ Initial.inner F S₀ n)
  price : FullMark.Prices F w cal₀ A M 2 v τ n (J₁ ∩ Initial.inner F S₀ n)
  growth : Seeds.Growth w D Z β η k n
  ctrl : Control obs cal₀ M C₁ (lim w.g k η)
  cost : RepeatMeasure.ReadyFee F w A C₁ n
  size : Pruning.SmallTrees w D Z (lim w.g k η) n
  logs : VelocityTest.logOK w.p A.A n

def limit (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) := ENNReal.ofReal (Volume.ceiling w F.base A)^lim w.g k η

def Paid (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε θ v η : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (y y₀ : H.verts) (u : Test a₀) :=
  u.Valid obs cal₀ d M ε k (b+1) ∧ u.Costs (F:=F) cal₀ A θ v (limit F w A k η) ∧
    (y ∈ a₀.J.verts → s(a₀.ξ.val.val,y.val) ∈ (graphOf a₀).edgeSet →
      s(a₀.ξ.val.val,y₀.val) ∈ keptSet a₀ → y.val ≠ y₀.val →
      ∀ x, Active a₀ (lim w.g k η) → ready obs ε η k a₀ x →
        Compatible w F.base A β k obs.hn (obs.hc x) a₀ →
        mask obs a₀ y y₀ x →
        Restriction.corrected F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x) ≤ RepeatTree.price w n →
        Reduction.loss n (Flight.adjusted F A (labels obs.hn (obs.hc x))) (graphOf a₀) ≤ RepeatTree.cost w →
        MarkCost.Strong F A a₀ (3/10) obs.hn (obs.hc x) →
        u.Captures obs d M v k b x 1)

end
end CoulombR12.RepeatCost
