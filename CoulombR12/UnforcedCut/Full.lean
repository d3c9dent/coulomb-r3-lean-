import CoulombR12.CutFree.Select

/-! Unforced omitted chord with no further restriction on the remaining readings. -/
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

abbrev Source (a₀ : Route w H) := (Fin n → PhasePoint) × Space a₀

lemma standard (a₀ : Route w H) : StandardBorelSpace (Source a₀) := by
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  have : StandardBorelSpace (Space a₀) := Interior.standardInner
  unfold Source
  infer_instance

def full (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (f : Chart a₀) (D τ δ : ℝ) :=
  tests F S d₀ f D τ δ (fun _ => (univ : Set (Source a₀))) Prod.snd Prod.fst

include bd small dp du live in
theorem ordinary (d₀ : Line a₀ N) (f : Chart a₀) (L : Volume.Shell a₀.q) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (full F S d₀ f D τ δ) ≤
      bill F w A N τ * power n (exponent τ δ) := by
  have := standard a₀
  exact (CutFree.collect (d₀:=d₀) (f:=f) (M₁:=1) (L:=L) (cal:=cal)
    (T:=fun _ => (univ : Set (Source a₀))) bd small dp du live
    (fun _ => MeasurableSet.univ) measurable_snd measurable_fst
    (fun _ _ => Or.inl rfl)).trans_eq (mul_one _)

include bd small dp du arg start path enter in
lemma accept : b ∈ full F S d₀ f D τ δ := by
  let h : Source a₀ := (history P 0,b)
  exact CutFree.accept (h:=h) (T:=fun _ => univ) (record:=Prod.snd) (initial:=Prod.fst)
    bd small dp du rfl arg start path enter (fun _ i a => ⟨i,a,mem_univ _⟩)

end
end CoulombR12.UnforcedCut
