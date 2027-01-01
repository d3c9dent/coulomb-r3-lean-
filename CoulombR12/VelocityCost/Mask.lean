import CoulombR12.VelocityVolume.Price

/-! Measurable velocity masks on the unlabelled stopped system and their consequences for the actual phase histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityCost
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

open VelocityPath (Wide Controlled radiusAt Smooth)
open VelocityVolume (Shape price ReadyFee bill area)
open VelocityTest (Row countM name)
open Admission (eligible domain_known ready request shift emptyBound)
attribute [local irreducible] Density.move
variable {χ ρ h τ : ℝ} {i₀ j₀ : Fin n} {e f₁ : Sym2 (Fin n)}
    {s : ℕ}


def mask (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (y : H.verts) (χ ρ θ : ℝ) (x : X₀) :=
  (1 ≤ χ ∨ Binned.Light F A (obs.paths x) (graphOf a₀) χ) ∧
    dist (x.val a₀.ξ.val.val) (x.val y.val) ≤ VelocityPath.radius F w*radiusAt n χ ρ θ

lemma known (len : a = A.Tbar) :
    Known (mask obs a₀ y χ ρ θ) := by
  refine Known.both (Known.either (Known.const _) ?_) ?_
  · exact Known.each fun i _ => Known.each fun j ne =>
      Known.le (LaunchCost.physical (obs:=obs) len ne) measurable_const
  exact Known.le (((measurable_pi_apply _).comp measurable_subtypeVal).dist
    ((measurable_pi_apply _).comp measurable_subtypeVal)) measurable_const

def Motion (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (P : GroupSystem n) (ρ : ℝ) :=
  Binned.Bound F w A P ∧ Controlled F w A ρ P

variable (sw : Wide F w θ n) (row : Row w.p ρ h)
    (mn : 3/10 ≤ χ) (paths : ∀ x, Motion F w A (obs.paths x) ρ)

include sw row mn paths in
lemma estimates (t : mask obs a₀ y χ ρ θ x₁) :
    ‖history (obs.paths x₁) 0 a₀.ξ.val‖ ≤ TreeVolume.spanR F.base w.β ∧
    (∀ u ∈ a₀.J.verts, Smooth F w (obs.paths x₁) u.val (radiusAt n χ ρ θ)) ∧
    dist (history (obs.paths x₁) 0 a₀.ξ.val) (history (obs.paths x₁) 0 y) ≤
      VelocityPath.radius F w*radiusAt n χ ρ θ := by
  have r := obs.first x₁
  obtain ⟨p,c⟩ := paths x₁
  refine ⟨VelocityPath.bounded p obs.hn _ ⟨le_rfl,r.pos.le⟩,?_,?_⟩
  · intro u h
    exact VelocityPath.admits sw p c row.pos (VelocityPath.physical r) t.1 mn
      obs.hn _ ⟨u,h,rfl⟩
  rw [obs.initial];exact t.2

end
end CoulombR12.VelocityCost
