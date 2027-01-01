import CoulombR12.CommonStop.Tests

/-! Event estimates with any number of extra restrictions on the common cycles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CommonStop
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Admissible returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
open Hierarchy (Coarse Fine mu)
open CoulombR3.Section4.Rates (below linear rank_cap rank_gaps coarseRank lastRank positive)
variable {ψ lam : ℝ} {K G : ℕ}
set_option maxRecDepth 4096
open Assembly (Terms)
open CoulombR3.Section3.Stop (Decay)
open CoulombR3.Section4.Marginal (Free)

namespace Study
variable (s : Study F W e) {X : Set (State n)}

def measureTest (F : FlowData a σ) {n : ℕ} {X : Set (State n)} (A : X → Prop) :=
  samples F.extended (Fin n) (Subtype.val '' {x | A x})

/-- All estimates are uniform over choices of observation on the Borel set.
The last field admits arbitrary further restrictions on a witnessing cycle. -/
structure Paid (o : s.Obs X) (p : ℝ≥0∞) : Prop where
  first : samples F.extended (Fin n) o.event ≤ p
  plain : measureTest F (s.equality o) ≤ p
  velocity : measureTest F (VelocityCost.Occurs o) ≤ p
  repeated : measureTest F (RepeatCost.Event o) ≤ p
  interval : measureTest F (PhysicalCost.interval o (s.w.g+1)) ≤ p
  cycle : measureTest F o.cycle ≤ p
  pair : measureTest F o.pair ≤ p
  launch : measureTest F o.launch ≤ p
  restricted : ∀ R : X → Prop, measureTest F (fun x => o.cycle x ∧ R x) ≤ p

theorem paid (o : s.Obs X) {p : ℝ≥0∞} (h : samples F.extended (Fin n) o.event ≤ p) :
    s.Paid o p := by
  have a : ∀ {R : X → Prop}, (∀ {x}, R x → o.hit x) → measureTest F R ≤ p :=
    fun {R} h₁ => (measure_mono (image_mono (show {x | R x} ⊆ {x | o.hit x} from fun _ v => h₁ v))).trans h
  exact ⟨h,a (s.plain (o:=o)),a (s.velocity (o:=o)),a (s.repeated (o:=o)),
    a (s.interval (o:=o)),a (s.cyclic (o:=o)),a (s.marks (o:=o)),a (s.launches (o:=o)),
    fun _ => a fun h => s.cyclic (o:=o) h.1⟩

end Study

end
end CoulombR12.CommonStop
