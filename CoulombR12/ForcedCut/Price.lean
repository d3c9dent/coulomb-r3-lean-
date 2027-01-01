import CoulombR12.ForcedCut.Partition

/-! Sum all model indices using disjointness in one pin, with a different pin left for the cut. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForcedCut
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
variable {N i l m : ℕ} {p : Sym2 (Fin n)}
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
open CutTest (Budget Plain Window event Extra)
open PeakTree (Index level)
open CutControl (scale widen gap₀)
open CutVisits (total)
open DoubleVisit (Twice base)
open CoulombR12.Tree (μ₀ μ₁)
open ChordReturn (scales)
variable {δ : ℝ} (bd : Budget F S w A n N D τ) (small : τ ≤ μ₁/1000)

    (lo : μ₀/2 ≤ δ) (hi : δ ≤ 1-100*μ₁)
    (live : Plain a₀ N v)
    {k₀ : ↥(internal a₀)} {index : RoughPin → ℕ}
    {model : ℕ → Fin n → Force σ} {chart : ℕ → Chart a₀} {cut : Fin d₀.len}
    (prices : ∀ h i, (model h i).cost ≤ raw n (δ/2+6*τ))

variable (diff : k₀.val ≠ edge d₀ cut.val) (mi : Measurable index)

def bill (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (N : ℕ) :=
  CutTest.cost F w A N * CutTest.limit F w A

def tests (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (cut : Fin d₀.len) (k₀ : ↥(internal a₀))
    (index : RoughPin → ℕ) (model : ℕ → Fin n → Force σ)
    (chart : ℕ → Chart a₀) (D τ : ℝ) :=
  ⋃ h, sample F S d₀ cut k₀ index model chart D τ h

include bd small lo hi prices live mi diff in
theorem charge (L : Volume.Shell a₀.q) (chart : ℕ → Chart a₀) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀)
      (tests F S d₀ cut k₀ index model chart D τ) ≤
      bill F w A N * power n (exponent τ δ) := by
  have := UnforcedCut.standard a₀
  let ν := laws w cal A v L a₀.F
  have a (h : ℕ) : innerLaw ν (internal a₀) (sample F S d₀ cut k₀ index model chart D τ h) ≤
      CutTest.cost F w A N * power n (exponent τ δ) * ν k₀.val (part index h) :=
    CutTest.price bd (window bd small lo hi (cost prices h d₀)) live
      (allow bd small hi prices h _) (seen_meas mi k₀ h) measurable_snd measurable_fst L
      (extra diff ν h _ (chart h) index)
  apply (measure_iUnion_le _).trans
  refine (tsum_le_tsum (fun h => a h)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right ((sum mi _).trans (CutTest.total bd live L _ k₀.property)) _).trans_eq ?_
  unfold bill
  ac_rfl

end
end CoulombR12.ForcedCut
