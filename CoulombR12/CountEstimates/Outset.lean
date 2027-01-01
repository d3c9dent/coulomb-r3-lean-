import CoulombR12.CountEstimates.Prescribed
import CoulombR12.Monitor.Tests

/-! Proposition p:start with strict rank inequalities and all stops excluded on a common Borel event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CountEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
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

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}

variable (setup : Graph.Setup P) (date : 0 ≤ P.t₁) (slot : i ≤ w.g)
open Chords (available)
set_option maxRecDepth 4096

open Returns
open FirstEquality (boundAt)

/-- There is a Borel set with a polynomially small complement, simultaneously
for all realizations of the initial sample and all admissible target choices. -/
theorem proposition_start {W : Weights} (h : Admissible W F.toDensity)
    (p : Initial.limits F w A) :
    ∃ G : ∀ n, Set (State n), (∀ n, MeasurableSet (G n)) ∧
      CoulombR12.High F.extended (fun n y => y ∈ G n) ∧
      Tendsto (fun n => samples F.extended (Fin n) (G n)ᶜ) atTop (𝓝 0) ∧
      ∀ {n : ℕ} {P : GroupSystem n} {y : State n} {s : ℝ}, y ∈ G n →
      Strong.IsOrbit F.extended y s P → ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
        (D Z : ℝ) (Λ : Finset ℝ) (t : Monitor.Targets) (x : Free n),
      ¬Monitor.fires F w A D Z Λ t hn hc x 0 ∧
      ∀ g ≤ w.R, Graph.rank (Initial.background F) A D Z hn (labels hn hc) g 0 <
        (n:ℝ)^rankThreshold w.K w.δ g := by
  obtain ⟨b,bp,floor⟩ := Scales.floor_exists w
  have high := Initial.proposition_start F w A h p bp
  refine ⟨High.domain F.extended (fun _ => Initial.clean F w A b),fun _ => High.dom_meas,
    high.full,high.full.limit,?_⟩
  intro n P y s gy o hn hc D Z Λ t x
  have init := High.valid gy P s o
  exact ⟨Monitor.no_zero init floor,fun g hg => lt_of_not_ge fun f =>
    init.ranks D Z hn hc ⟨g,hg,f⟩⟩

end
end CoulombR12.CountEstimates
