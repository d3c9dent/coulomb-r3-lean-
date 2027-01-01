import CoulombR12.ForcedCut.Price

/-! Choose the charts in advance. The recorded model then supplies an actual hit. -/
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

def Works (F : FlowData a σ) (d₀ : Line a₀ N) (v : ℝ)
    (model : ℕ → Fin n → Force σ) (chart : ℕ → Chart a₀) :=
  ∀ h, RootMove.controls F (model h) a₀ v (d₀.f 0).val (N+1) (chart h)

lemma charts (F : FlowData a σ) (d₀ : Line a₀ N) (v : ℝ)
    (model : ℕ → Fin n → Force σ) (e : (graphOf a₀).edgeSet.ncard ≤ N) :
    ∃ chart, Works F d₀ v model chart := by
  choose chart y using fun h => RootMove.reach (a₀:=a₀) (d₀.f 0).property e F (model h) v
  exact ⟨chart,y⟩

include bd small lo hi prices in
theorem hit (path : Works F d₀ v model chart)
    (arg : DataAt F a₀ P (model (index (b.2 k₀))) v (raw n error) b)
    (one : ∀ h, model h (vertex d₀ 0) = 0 ∨ model h (vertex d₀ d₀.len) = 0)
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (enter : Twice P (vertex d₀ 0) (vertex d₀ d₀.len) (cell σ F.base.L0) (raw n error))
    (large : scale₀ n ≤ ‖(pre (CutFree.pick b d₀ cut)).2‖) :
    b ∈ tests F S d₀ cut k₀ index model chart D τ := by
  let h := index (b.2 k₀)
  let x : UnforcedCut.Source a₀ := (history P 0,b)
  have u : x ∈ seen k₀ index h := rfl
  refine mem_iUnion.mpr ⟨h,?_⟩
  exact CutTest.hit (h:=x) (initial:=Prod.fst) (record:=Prod.snd)
    bd (window bd small lo hi (cost prices h d₀)) u rfl arg start
    (model_at (one h)) (path h) enter (Or.inl le_rfl) (large.trans (le_max_right ..))

end
end CoulombR12.ForcedCut
