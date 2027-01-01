import CoulombR12.CycleDates.Gap

/-! Pointwise charges on the actual shell and the compact family of internal measurements. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBill
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]

structure Point (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η : ℝ) (k b : ℕ) (a₀ : Specification.Route w H) where
  z : Entry obs cal ε η k a₀
  p : Pins.Times n
  ht : p ∈ dates z d M b
  find : Found z p
  shell : Volume.Shell a₀.q
  onShell : Volume.OnShell shell a₀.F obs.hn (obs.hc z.x)
  y : Phases (Ed a₀.q) × PhasePoint
  rel : Seeds.reads (Seat.zero a₀) (obs.paths z.x) (project a₀.q p) (boxScaleP0 n v) y

variable (x₁ : Point obs cal d M ε v η k b a₀)
namespace Point

abbrev record (x₁ : Point obs cal d M ε v η k b a₀) := recorded a₀ (project a₀.q x₁.p) x₁.y
abbrev paths (x₁ : Point obs cal d M ε v η k b a₀) := obs.paths x₁.z.x
abbrev cost (x₁ : Point obs cal d M ε v η k b a₀) :=
  CyclePair.charge F A a₀ obs.hn (obs.hc x₁.z.x)
abbrev wt (x₁ : Point obs cal d M ε v η k b a₀) :=
  Graph.sums F.base A (labels obs.hn (obs.hc x₁.z.x)) x₁.paths.t₁

end Point

def Bound (θ : ℝ) (K : ℝ≥0∞) (u : Point obs cal d M ε v η k b a₀ → Prop) :=
  ∀ L : Volume.Shell a₀.q, ∃ g : Space a₀ → ℝ≥0∞, Measurable g ∧
    (∫⁻ s, g s ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) ≤ K * Seeds.target θ v a₀ ∧
    ∀ x : Point obs cal d M ε v η k b a₀, x.shell = L → u x → x.cost ≤ g x.record

lemma expense {g : Space a₀ → ℝ≥0∞} (m : Measurable g)
    (ν : Ed a₀.q → Measure RoughPin) [∀ j, SigmaFinite (ν j)] :
    localCost ν (internal a₀) (g ∘ read (internal a₀)) =
      ∫⁻ s, g s ∂innerLaw ν (internal a₀) := by
  rw [innerLaw,lintegral_prod _ m.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro u
  change g (read _ (Seeds.extend (internal a₀) (z,u))) = g (z,u)
  rw [Seeds.read_extend]

end
end CoulombR12.CycleBill
