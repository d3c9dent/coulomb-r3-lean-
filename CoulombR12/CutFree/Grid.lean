import CoulombR12.CutTest.Hit

/-! Unforced separation and cutoff scales, including the saturated branch. -/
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

def radius (n : ℕ) (δ : ℝ) := raw n (base δ)

def band (n : ℕ) (δ τ : ℝ) (h : Index τ) := scale n (radius n δ) τ h

def span (n : ℕ) (D δ τ : ℝ) (h : Index τ) := total n D τ (band n δ τ h)

include bd in
lemma pos (δ : ℝ) : 0 < radius n δ := Real.rpow_pos_of_pos (zero_lt_one.trans bd.nn) _

include bd small dp du in
theorem size :
    (n:ℝ)^(-(1:ℝ)) ≤ radius n δ ∧ radius n δ ≤ (n:ℝ)^(-τ) ∧ radius n δ ≤ 1 := by
  have u : radius n δ ≤ (n:ℝ)^(-τ) := Real.rpow_le_rpow_of_exponent_le bd.nn.le
    (by unfold base; linarith [scales.2.1])
  exact ⟨Real.rpow_le_rpow_of_exponent_le bd.nn.le (by unfold base; linarith [scales.2.1]),
    u,u.trans (Real.rpow_le_one_of_one_le_of_nonpos bd.nn.le (neg_nonpos.mpr bd.tp.le))⟩

include bd in
lemma below (δ : ℝ) (h : Index τ) : radius n δ ≤ band n δ τ h :=
  le_mul_of_one_le_right (pos bd δ).le
    (Real.one_le_rpow bd.nn.le (PeakTree.level_nn bd.tp h))

include bd small dp du in
theorem window (h : Index τ) :
    Window n (0:Force σ) D τ (base δ) (band n δ τ h) (span n D δ τ h) (2*τ) 0 := by
  have m := size bd small dp du
  have p := pos bd δ
  have u := CutVisits.range bd.endpt m.2.1 bd.nn.le bd.tp p (below bd δ h)
  have y := Real.one_le_rpow bd.nn.le bd.tp.le
  have t := le_mul_of_one_le_left p.le y
  exact ⟨p.trans_le (below bd δ h),m.2.1,m.1.trans t,u,min_le_left ..,
    by rw [Force.cost_zero];exact (p.le.trans t).trans u,
    min_le_right ..,by simp [multiplier]⟩

lemma allow (d₀ : Line a₀ N) (i : ℕ) (l : 0 ≤ q) :
    Allowed F a₀ 0 (edge d₀ i) q := by
  simp [Allowed]
  exact div_nonneg l (by norm_num)

end
end CoulombR12.CutFree
