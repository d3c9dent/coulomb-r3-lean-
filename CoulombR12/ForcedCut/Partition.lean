import CoulombR12.ForcedCut.Choice

/-! Disintegrate over the countable force index selected by the distinguished reading. -/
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

open UnforcedCut (Source)
def part (index : RoughPin → ℕ) (h : ℕ) := {u | index u = h}

def seen (k₀ : ↥(internal a₀)) (index : RoughPin → ℕ) (h : ℕ) :=
  {x : Source a₀ | x.2.2 k₀ ∈ part index h}

lemma seen_meas (mi : Measurable index) (k₀ : ↥(internal a₀)) (h : ℕ) :
    MeasurableSet (seen k₀ index h) :=
  (mi.comp ((measurable_pi_apply _).comp measurable_snd.snd)) (measurableSet_singleton h)

lemma sum (mi : Measurable index) (μ : Measure RoughPin) :
    (∑' h, μ (part index h)) ≤ μ univ := by
  have d : Pairwise (Disjoint on part index) := by
    intro i j ne
    exact disjoint_left.mpr fun _ x y => ne (Eq.trans (Eq.symm x) y)
  have m (h) : MeasurableSet (part index h) := mi (measurableSet_singleton _)
  rw [← measure_iUnion d m]
  exact measure_mono (subset_univ _)

def sample (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (cut : Fin d₀.len) (k₀ : ↥(internal a₀))
    (index : RoughPin → ℕ) (model : ℕ → Fin n → Force σ)
    (chart : ℕ → Chart a₀) (D τ : ℝ) (h : ℕ) :=
  event F S d₀ (model h) (choose d₀ (model h)) (chart h) τ
    (raw n error) (scale₀ n) D cut.val cut.isLt (seen k₀ index h) Prod.snd Prod.fst

variable (diff : k₀.val ≠ edge d₀ cut.val)
include diff in
lemma extra (ν : Ed a₀.q → Measure RoughPin) (h : ℕ) (V : Fin n → Force σ)
    (f : Chart a₀) (index : RoughPin → ℕ) :
    Extra ν (ν k₀.val (part index h)) F d₀ V f (raw n error) (scale₀ n)
      cut.val cut.isLt (seen k₀ index h) Prod.snd Prod.fst := by
  refine Or.inr ⟨_,k₀.property,diff,fun z =>
    CutMarginal.subset (part index h) le_rfl diff ?_⟩
  rintro g ⟨x,a,u,e,_⟩
  have m : (Prod.snd x).2 k₀ ∈ part index h := a.1
  rw [e] at m
  exact m

end
end CoulombR12.ForcedCut
