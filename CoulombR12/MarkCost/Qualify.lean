import CoulombR12.MarkCost.Rest

/-! A second mark or a large ordinary edge pays the remaining polynomial costs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkCost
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
variable {j₂ : Ed a₀.q} {δ χ τ : ℝ}
    (mark : j₂ ∈ marks a₀)
    (price : FullMark.Prices F w cal₀ A M C₀ v τ n J₁)
attribute [local irreducible] Density.move

open Flight (adjusted adjusted_pos)
open VelocityTest (keptSet)
variable {e e₂ : Sym2 (Fin n)} (h : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (co : Compatible w F.base A β k hn hc a₀) (cut : a₀.cut = none)
    (caps : 4*w.α < min A.κ (10*A.a))
    (debt : Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ δ)

def Strong (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (χ : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∃ e ∈ (graphOf a₀).edgeSet, ¬Marks.marked F.base A.ψ (labels hn hc e) ∧
    (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) P.t₁ e

def limit (a₀ : Specification.Route w H) (δ χ : ℝ) :=
  if 2 ≤ (marks a₀).card then δ else δ-χ

def Margin (w : Coordinates.Range) (A : Graph.Settings) (v θ τ δ χ : ℝ) :=
  δ + overhead A v + 4*Measured.loss A v + 2*τ + 10*θ + 24*v*w.g ≤ min Initial.ud χ

include mark in
theorem enough (nn : 1 ≤ (n:ℝ)) (vp : 0 ≤ v) (p : Margin w A v θ τ δ χ) :
    Payable a₀ j₂ A θ v τ (power n (limit a₀ δ χ)) := by
  refine payable nn vp ?_
  unfold Margin at p
  unfold limit
  split
  next h =>
    refine (le_min_iff.mp p).1.trans ?_
    apply le_mul_of_one_le_right Initial.ud_pos.le
    rw [Finset.card_erase_of_mem mark]
    exact_mod_cast (show 1 ≤ (marks a₀).card - 1 by omega)
  exact le_trans (by linarith only [(le_min_iff.mp p).2]) (mul_nonneg Initial.ud_pos.le
    (Nat.cast_nonneg _))

include h co debt cut caps mark in
theorem under {r : ℝ} (big : w.ζ < χ) (cheap : B₀ ≤ power n r)
    (plus : 2 ≤ (marks a₀).card ∨ Strong F A a₀ χ hn hc) :
    rest F.base A a₀ j₂ hn hc * B₀ ≤ power n (limit a₀ (δ+r) χ) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_right cheap _).trans
  unfold limit
  split
  · rw [power_plus np]
    exact mul_le_mul_left (rest_le h co debt j₂) _
  next e =>
    obtain ⟨j,m,l,u⟩ := plus.resolve_left e
    rw [show δ+r-χ = (δ-χ)+r by ring,power_plus np]
    exact mul_le_mul_left (rest_heavy mark h co cut caps debt big m l u) _

end
end CoulombR12.MarkCost
