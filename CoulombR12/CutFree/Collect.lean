import CoulombR12.CutFree.Grid

/-! Sum over the finite separation grid and all possible inner cut positions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutFree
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
open CutTest (Budget Plain Window event Extra)
open PeakTree (Index level)
open CutControl (scale widen gap₀)
open CutVisits (total)
open DoubleVisit (Twice base)
open CoulombR12.Tree (μ₀ μ₁)
open ChordReturn (scales)
variable {δ : ℝ} (bd : Budget F S w A n N D τ) (small : τ ≤ μ₁/1000)
    (dp : 0 ≤ δ) (du : δ ≤ 1-μ₁/3) (live : Plain a₀ N v)

def bill (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (N : ℕ) (τ : ℝ) :=
  (Fintype.card (Index τ) : ℝ≥0∞) * N * CutTest.cost F w A N

def exponent (τ δ : ℝ) := δ+μ₁/16+12*τ-1

def tests (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (d₀ : Line a₀ N) (f : Chart a₀) (D τ δ : ℝ)
    (T : Fin d₀.len → Set B) (record : B → Space a₀) (initial : B → Fin n → PhasePoint) :=
  ⋃ h : Index τ, ⋃ i : Fin d₀.len,
    event F S d₀ 0 0 f τ (radius n δ) (band n δ τ h) (span n D δ τ h) i.val i.isLt
      (T i) record initial

lemma finite {Y : Type} [MeasurableSpace Y] (μ : Measure Y) {ι : Type} [Fintype ι]
    (g : ι → Set Y) (u : ∀ i, μ (g i) ≤ M) : μ (⋃ i, g i) ≤ Fintype.card ι * M := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => u i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {T : Fin d₀.len → Set B}
    (mt : ∀ i, MeasurableSet (T i)) (mr : Measurable record) (mi : Measurable initial)
    (ext : ∀ h : Index τ, ∀ i : Fin d₀.len,
      Extra (laws w cal A v L a₀.F) M₁ F d₀ 0 f (radius n δ) (band n δ τ h)
        i.val i.isLt (T i) record initial)

include bd small dp du live mt mr mi ext in
theorem collect :
    innerLaw (laws w cal A v L a₀.F) (internal a₀)
      (tests F S d₀ f D τ δ T record initial) ≤
        bill F w A N τ * power n (exponent τ δ)*M₁ := by
  let C := CutTest.cost F w A N * power n (exponent τ δ)*M₁
  refine (finite _ _ (M:=(d₀.len:ℝ≥0∞)*C) ?_).trans ?_
  · intro h
    refine (finite _ _ (M:=C) ?_).trans_eq (by rw [Fintype.card_fin])
    intro i
    have e := window bd small dp du h
    have a := CutTest.price bd e live (allow d₀ i e.qp.le) (mt i) mr mi L (ext h i)
    rw [show rate τ (base δ) (2*τ) 0 = exponent τ δ by unfold rate base exponent;ring] at a
    exact a
  unfold C bill
  refine le_trans (mul_le_mul_right (mul_le_mul_left
    (Nat.cast_le.mpr d₀.bound : (d₀.len:ℝ≥0∞) ≤ N) _) _) ?_
  apply le_of_eq
  ac_rfl

end
end CoulombR12.CutFree
