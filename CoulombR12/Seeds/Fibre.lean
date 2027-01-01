import CoulombR12.Seeds.Head

/-! Accounting for the full normalization of every omitted clock. -/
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

open Passages.Graph (sums)
open Chords (clock headCost loss)
open FirstEquality (power power_plus power_le power_zero power_one power_times)
open Specification (omittedIntegral probabilities stitch)
variable {u : ℝ} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {J₀ : H.coe.Subgraph} {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {U₀ : Set (Times a₀.q)} {e₁ : Sym2 (Fin n)}
    (sch : Dates.Schedule cal A w.p d M P)
    (c : Compatible w B A β k hn hc a₀)
    (zeta : A.ζ = w.ζ)

def clocks (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (M : ℝ)
    (a₀ : Specification.Route w H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  clock B A w a₀.i M (labels hn hc)

def treeLaw (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (M : ℝ)
    (a₀ : Specification.Route w H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Measure.pi (clocks w B A M a₀ hn hc ∘ label a₀.q)

def invFactor (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (a₀ : Specification.Route w H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Restriction.inverse B A a₀.q (inside a₀.q a₀.J) hn hc

include c sch zeta in
lemma balance :
    ENNReal.ofReal (bill w B A (labels hn hc) (graphOf a₀) H) *
      (∏ e ∈ omitted a₀.q, clocks w B A M a₀ hn hc e univ) ≤
    head w a₀ * invFactor w B A a₀ hn hc := by
  let f := labels hn hc
  let d₀ := graphOf a₀
  have pos (j : ℕ) : 0 ≤ slope w B A f d₀ j := by unfold slope tilt29; positivity
  have nn (e) : 0 ≤ sums B A f P.t₁ e :=
    (sch.setup.total_pos B A (f e) ⟨sch.date.le,le_rfl⟩).le
  have m : (∏ e ∈ omitted a₀.q, clocks w B A M a₀ hn hc e univ) =
      ENNReal.ofReal (∏ e ∈ omitted a₀.q, sums B A f P.t₁ e) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => nn e)]
    exact Finset.prod_congr rfl fun e _ => Chords.clock_total sch (f e) _
  rw [m,invFactor]
  refine le_trans ?_ (mul_le_mul_left (overhead c) _)
  rw [mul_assoc (headCost ..)]
  refine le_trans ?_ (mul_le_mul_right (cap sch c zeta) _)
  have p : 0 ≤ 40^H.edgeSet.ncard * slope w B A f d₀ (Pins.rankH (flags B A.ψ f) H) :=
    mul_nonneg (by positivity) (pos _)
  have r : 0 ≤ ∏ e ∈ omitted a₀.q, sums B A f P.t₁ e := Finset.prod_nonneg fun e _ => nn e
  rw [headCost,← ENNReal.ofReal_mul p,mul_comm (ENNReal.ofReal (bill ..)),←ENNReal.ofReal_mul r,
    bill,Pins.retainedCost,Pins.outerWeight]
  apply le_of_eq
  congr 1
  unfold f
  ring

end
end CoulombR12.Seeds
