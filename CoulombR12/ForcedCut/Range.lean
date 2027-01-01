import CoulombR12.UnforcedCut.Slow

/-! Uniform force loss and endpoint radius for the fast alternative. -/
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

def error := 65*μ₁
def scale₀ (n : ℕ) := (n:ℝ)^(-32*μ₁)
def loss (τ δ : ℝ) := (τ+(δ/2+6*τ)-(τ+error))*(3/2)
def exponent (τ δ : ℝ) := rate τ error (τ+32*μ₁) (loss τ δ)

include bd small lo hi in
lemma window (c : U.cost ≤ raw n (δ/2+6*τ)) :
    Window n U D τ error (scale₀ n) D (τ+32*μ₁) (loss τ δ) := by
  have nn := bd.nn.le
  have tp := bd.tp
  have np := zero_lt_one.trans bd.nn
  have m := scales.2.1
  have d := scales.2.2
  have u : raw n error ≤ (n:ℝ)^(-τ) := Real.rpow_le_rpow_of_exponent_le nn
    (by unfold error; linarith only [small,IntervalChord.scale.2])
  have l : (n:ℝ)^(-(1:ℝ)) ≤ raw n error :=
    Real.rpow_le_rpow_of_exponent_le nn (by unfold error;linarith only [m])
  have e : (n:ℝ)^τ * raw n error = raw n (τ+error) := by
    unfold Marks.raw
    rw [←Real.rpow_add np]
    congr 1
    ring
  refine ⟨Real.rpow_pos_of_pos np _,u,l.trans (le_mul_of_one_le_left
    ((Real.rpow_pos_of_pos np _).le.trans l) (Real.one_le_rpow nn tp.le)),
    ?_,le_rfl,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left u (Real.rpow_pos_of_pos np _).le).trans ?_
    rw [←Real.rpow_add np,add_neg_cancel,Real.rpow_zero]
    exact bd.endpt.one
  · exact c.trans ((Real.rpow_le_one_of_one_le_of_nonpos nn
      (by linarith only [hi,small,m])).trans bd.endpt.one)
  · rw [scale₀,←Real.rpow_add np,show -32*μ₁+(τ+32*μ₁) = τ by ring]
    exact bd.big
  rw [e]
  exact ExtraCost.loss nn (show 4 ≤ (n:ℝ)^τ by linarith only [bd.first.add]) c
    (by unfold error; linarith only [m,d,tp,lo])

end
end CoulombR12.ForcedCut
