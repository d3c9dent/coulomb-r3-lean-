import CoulombR12.CutTest.Data

/-! An event on internal readings, with the unknown trajectory retained only as a witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutTest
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
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}
open Returns.Chart (Twin)
open AnchorMeasure (allows amount amount_meas roots integrate)
open Interior (size size_center)
open CutControl (ends Fits Large Aligned Allowed)
variable {τ : ℝ} {L : Volume.Shell a₀.q} {A : Graph.Settings} {cal : Calibration F.base}
    {ν : Ed a₀.q → Measure RoughPin} [∀ j, SigmaFinite (ν j)]
    {j₂ : Ed a₀.q} {E : Set (Ed a₀.q → RoughPin)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}
open CutAverage (row)
open FirstEquality (power)
variable {C : ℝ≥0∞} {test : (Ed a₀.q → RoughPin) → Prop}
open FirstEquality (power_le power_plus power_zero)
open Returns.Chart (multiplier multiplier_pos)
open Marks (raw)
open CutControl (mass pad pad_big)
open CutAverage (price whole)
open CutMarginal (matchesAll Point Outer)
variable {Q p ξ ρ ω : ℝ} {U : Force σ}
open Returns (Weights Threshold)
open CutRate (pay rate)
open CutVisits (Bound Model)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)} {D : ℝ} {good : i < d₀.len}

def pick (F : FlowData a σ) (d₀ : Line a₀ N) (V : Fin n → Force σ) (f : Chart a₀)
    (r q : ℝ) (i : ℕ) (hi : i < d₀.len)
    (s₀ : Set B) (record : B → Space a₀) (initial : B → Fin n → PhasePoint) :=
  {h ∈ s₀ | matchesAll F a₀ V (initial h) r (record h) ∧
    Large ((record h).2 ⟨edge d₀ i,CutPath.mem d₀ hi⟩) r q ∧
    dist (f.run (record h)) (initial h (vertex d₀ 0)) ≤ RootMove.step F (N+1)*r}

def event (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (V : Fin n → Force σ) (U : Force σ) (f : Chart a₀)
    (τ r q Q : ℝ) (i : ℕ) (hi : i < d₀.len)
    (s₀ : Set B) (record : B → Space a₀) (initial : B → Fin n → PhasePoint) :=
  whole (pick F d₀ V f r q i hi s₀ record initial) record initial d₀ r
    (CutVisits.target F S n τ ((n:ℝ)^τ*r) Q U)

omit [StandardBorelSpace B] in
lemma pick_meas (ms : MeasurableSet s₀) (mr : Measurable record) (mi : Measurable initial) :
    MeasurableSet (pick F d₀ V f r q i good s₀ record initial) :=
  ms.inter ((CutMarginal.matches_meas F V mr mi r).inter
    ((CutMarginal.large_meas ((measurable_pi_apply _).comp mr.snd) r q).inter
      (measurableSet_le ((f.known.comp mr).dist ((measurable_pi_apply _).comp mi))
        measurable_const)))

end
end CoulombR12.CutTest
