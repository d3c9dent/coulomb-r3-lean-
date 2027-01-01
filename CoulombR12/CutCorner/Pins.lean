import CoulombR12.CutCorner.Sharp

/-! Compare the two external vertices at fixed remaining readings without fixing either of the two integrated pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutCorner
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
open VelocityPath (Smooth errorFee)
open ChordData (sharp)
open ChordFlight (Near)
variable {i₃ i₄ : Fin d₀.len} {P' : GroupSystem n}
    {h₁ h₂ : RoughPin}

variable (c₀ : Corner d₀ i₃)

def fill (c₀ : Corner d₀ i₃) (g : Ed a₀.q → RoughPin) (p q : RoughPin) :=
  update (update g (edge d₀ c₀.l.val) p) (edge d₀ i₃.val) q

lemma fixed (g : Ed a₀.q → RoughPin) (p q p' q' : RoughPin) :
    CutControl.Common d₀ (fill c₀ g p q) (fill c₀ g p' q')
      (min c₀.x c₀.y) (max c₀.x c₀.y) := by
  intro i hi out
  have := c₀.whereAt
  have a : edge d₀ i ≠ edge d₀ i₃.val :=
    fun e => (show i ≠ i₃.val by omega) (CutPath.unique d₀ hi i₃.isLt e)
  have b : edge d₀ i ≠ edge d₀ c₀.l.val :=
    fun e => (show i ≠ c₀.l.val by omega) (CutPath.unique d₀ hi c₀.l.isLt e)
  simp only [fill,update_of_ne a,update_of_ne b]

structure Pair (F : FlowData a σ) (c₀ : Corner d₀ i₃) (z : Twin)
    (g : Ed a₀.q → RoughPin) (P : GroupSystem n) : Prop where
  actual : Restore.Actual F.base P
  left : Smooth F w P (vertex d₀ c₀.x) (boxScaleP0 n μ₀)
  right : Smooth F w P (vertex d₀ c₀.y) (boxScaleP0 n μ₀)
  fit : ∃ p q, CutControl.Fits F d₀ 0 (history P 0) (CutFree.radius n μ₀) (fill c₀ g p q) z

theorem close (aa : Fee F w N n) (nn : 1 ≤ (n:ℝ))
    (a₁ : Pair F c₀ z g P) (a₂ : Pair F c₀ z g P') :
    Triangle.common P P' (vertex d₀ c₀.x) (vertex d₀ c₀.y) := by
  obtain ⟨p,q,x⟩ := a₁.fit
  obtain ⟨p',q',y⟩ := a₂.fit
  have := c₀.whereAt
  have b := CutControl.sides x y (fixed c₀ g p q p' q') (by omega) (by omega)
  refine ⟨follow aa a₁.actual a₁.left a₂.left ?_ nn,follow aa a₁.actual a₁.right a₂.right ?_ nn⟩
  · rcases le_total c₀.x c₀.y with e|e
    · rw [min_eq_left e] at b
      exact b.1
    rw [max_eq_left e] at b
    exact b.2
  rcases le_total c₀.x c₀.y with e|e
  · rw [max_eq_right e] at b
    exact b.2
  rw [min_eq_right e] at b
  exact b.1

end
end CoulombR12.CutCorner
