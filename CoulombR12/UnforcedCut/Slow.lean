import CoulombR12.UnforcedCut.Second

/-! Recover the extra small-velocity factor at a distinct pin, even when the designated edge lies on the path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnforcedCut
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
    (dp : 0 ≤ δ) (du : δ ≤ 1-μ₁/3) (live : Plain a₀ N v)
open CutFree (Admits pick radius tests bill band exponent)
variable (arg : DataAt F a₀ P 0 v (CutFree.radius n δ) b)
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (path : RootMove.controls F 0 a₀ v (d₀.f 0).val (N+1) f)
    (enter : Twice P (vertex d₀ 0) (vertex d₀ d₀.len)
      (cell σ F.base.L0) (CutFree.radius n δ))
    {k₀ : ↥(internal a₀)}

def slow (n : ℕ) := (n:ℝ)^(-31*μ₁)

def special (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (f : Chart a₀) (k₀ : ↥(internal a₀)) (D τ δ : ℝ) :=
  tests F S d₀ f D τ δ (quiet d₀ k₀ (slow n)) Prod.snd Prod.fst

include bd live in
lemma saving (d₀ : Line a₀ N) (f : Chart a₀) (k₀ : ↥(internal a₀)) (L : Volume.Shell a₀.q)
    (i : Fin d₀.len) (r q : ℝ) :
    Extra (laws w cal A v L a₀.F) (power n (τ-62*μ₁)) F d₀ 0 f r q i.val i.isLt
      (quiet d₀ k₀ (slow n) i) Prod.snd Prod.fst := by
  let k := other d₀ k₀ i
  have np := zero_lt_one.trans bd.nn
  have ep : 0 < slow n := Real.rpow_pos_of_pos np _
  have l := live.off _ k.property
  have t : laws w cal A v L a₀.F k.val {u : RoughPin | ‖(pre u).2‖ ≤ slow n} ≤
      power n (τ-62*μ₁) := by
    refine (CutWindow.velocity ep live.vp live.vl l.1 l.2 bd.first L
      (fun u m => (norm_snd_le (pre u).2).trans m)).trans_eq ?_
    unfold FirstEquality.power slow
    rw [sq,← Real.rpow_add np,← Real.rpow_add np]
    congr 2
    ring
  refine Or.inr ⟨_,k.property,ne d₀ k₀ i,fun z =>
    CutMarginal.subset _ t (ne d₀ k₀ i) ?_⟩
  rintro g ⟨h,a,u,e,_⟩
  have y : ‖(pre ((Prod.snd h).2 k)).2‖ ≤ slow n := a.1
  rw [e] at y
  exact y

include bd small dp du live in
theorem charge (d₀ : Line a₀ N) (f : Chart a₀) (k₀ : ↥(internal a₀)) (L : Volume.Shell a₀.q) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (special F S d₀ f k₀ D τ δ) ≤
      bill F w A N τ * power n (exponent τ δ) * power n (τ-62*μ₁) := by
  have := standard a₀
  exact CutFree.collect bd small dp du live (known d₀ k₀ (slow n))
    measurable_snd measurable_fst (fun _ i => saving bd live d₀ f k₀ L i _ _)

include bd small dp du arg start path enter in
lemma slow_hit (e : ‖(pre (b.2 k₀)).2‖ ≤ slow n) : b ∈ special F S d₀ f k₀ D τ δ := by
  let h : Source a₀ := (history P 0,b)
  exact CutFree.accept (h:=h) (record:=Prod.snd) (initial:=Prod.fst)
    bd small dp du rfl arg start path enter (separate d₀ h _ e)

end
end CoulombR12.UnforcedCut
