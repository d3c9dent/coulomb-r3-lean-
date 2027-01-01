import CoulombR12.Admission.Trial

/-! Recover the full data from a code and free the exterior pins after applying the exceptional bound. -/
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
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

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

def Reaches (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε v : ℝ) (k b : ℕ) (J₁ : Set PhasePoint)
    (a₀ : Specification.Route w H) (o : Bool) (T₁ : Set (X₀ × Pins.Times n)) (root : H.verts)
    (R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint) :=
  ∀ x t, (x,t) ∈ T₁ → ∀ L p z, times p = project a₀.q t →
    (∀ j, -A.Tbar ≤ (p j).1) →
    Data F w cal₀ A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times p) (points p z) (obs.paths x) obs.hn (obs.hc x) →
    ∀ g, (∀ j ∈ internal a₀, ¬tagged a₀.F a₀.q j → p j = g j) →
      closedBall (x.val root.val) (boxScaleP0 n v) ⊆ R₂ g

def origin (a₀ : Specification.Route w H) (root : H.verts) (u : Sources a₀) :=
  u.1.1 root.val

def extract (a₀ : Specification.Route w H) (u : Sources a₀) :=
  read (internal a₀) u.2

lemma data {t' : Times a₀.q} {p : Ed a₀.q → RoughPin}
    (e : code a₀.q (boxScaleP0 n v) (p,z₁) =
      code a₀.q (boxScaleP0 n v) (observe (Seat.zero a₀) (x₁.val,t')))
    (sh : Volume.OnShell L₁ a₀.F obs.hn (obs.hc x₁))
    {m : MeasurableSet T₁}
    (r : Accepted F w cal₀ A Λ β d M ε D Z k b a₀
      (trial obs a₀ o m (U:=emptyBound a₀) (fun _ => measurable_const)) obs.hn (obs.hc x₁) t')
    (init : ∀ i, x₁.val i ∈ J₁) :
    times p = t' ∧ (∀ j, -A.Tbar ≤ (p j).1) ∧
    Data F w cal₀ A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times p) (points p z₁) (obs.paths x₁) obs.hn (obs.hc x₁) := by
  have t : times p = t' := congrArg Prod.fst e
  subst t'
  refine ⟨rfl,r.low,r.real,r.fit,?_,sh,r.paid,?_⟩
  · exact (Restriction.identify (α:=a₀.turn) (root:=a₀.origin) (use:=∅)
      (y₁:=points p z₁) (s:=boxScaleP0 n v) r.real (obs.initial x₁)).mp e
  rw [obs.initial]
  exact init

variable {m : MeasurableSet T₁}
    (acc : Eligible obs cal₀ d M ε k b a₀ o m)
    (init : ∀ x : X₀, ∀ j, x.val j ∈ J₁)
    (reach : Reaches obs cal₀ d M ε v k b J₁ a₀ o T₁ root R₂)

include acc init reach in
lemma live (ξ : Sources a₀) (h : ξ ∈ witnesses obs a₀ v T₁ L₁)
    (g : Ed a₀.q → RoughPin) (z : PhasePoint)
    (e : extract a₀ ξ = read (internal a₀) (g,z))
    (p : PhasePoint) (hp : p ∈ closedBall (origin a₀ root ξ) (boxScaleP0 n v)) :
    Interior.Live F w cal₀ A Λ β d M ε D Z v k b J₁ a₀ o L₁ root p g z ∧
      ∀ g', equal (Interior.marks a₀) g' g → p ∈ R₂ g' := by
  rcases ξ with ⟨y,q,z'⟩
  obtain ⟨⟨⟨x,t⟩,⟨ht,sh⟩,rfl⟩,c⟩ := h
  have zz : z' = z := congrArg Prod.fst e
  subst z'
  obtain ⟨t₀,lo,h₀⟩ := data c sh (acc x t ht) (init x)
  have eq (j) (u : j ∈ internal a₀) : q j = g j :=
    congrFun (congrArg Prod.snd e) ⟨j,u⟩
  refine ⟨⟨obs.paths x,obs.hn,obs.hc x,q,h₀,eq,?_⟩,?_⟩
  · rw [obs.initial]; exact hp
  intro g' e'
  exact reach x t ht _ q z t₀ lo h₀ g' (fun j m un =>
    (eq j m).trans (e' j fun i => un (Finset.mem_filter.mp i).2)) hp

end
end CoulombR12.Admission
