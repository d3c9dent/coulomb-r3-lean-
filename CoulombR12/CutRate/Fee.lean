import CoulombR12.CutRate.Exact

/-! The endpoint separation pays the square of the inverse cut visibility. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutRate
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
    (nn : 1 ≤ (n:ℝ)) (tp : 0 < τ) (rp : 0 < r) (qp : 0 < q)
    (Qp : 0 < Q)
open TwoChords (unitBallVolumeR3_pos)

def rate (τ ξ ρ ω : ℝ) := -1+2*ξ+8*τ+2*ρ+ω

include nn qp in
lemma fee_le (Qn : 0 ≤ Q) (ratio : Q ≤ q * (n:ℝ)^ρ)
    (mult : multiplier U ((n:ℝ)^τ * raw n ξ) ≤ (n:ℝ)^ω) :
    ENNReal.ofReal (fee n τ (raw n ξ) q Q U) ≤ power n (rate τ ξ ρ ω) := by
  have np := zero_lt_one.trans_le nn
  have pp : 0 < (n:ℝ)^τ * raw n ξ := by unfold Marks.raw;positivity
  have t := pow_le_pow_left₀ (div_nonneg Qn qp.le)
    ((div_le_iff₀ qp).mpr (ratio.trans_eq (mul_comm ..))) 2
  apply ENNReal.ofReal_le_ofReal
  have mp := multiplier_pos U pp
  unfold fee
  refine (mul_le_mul (mul_le_mul_of_nonneg_left t
    (show 0 ≤ (n:ℝ)^(8*τ)*(raw n ξ)^2 by positivity)) mult mp.le (by positivity)).trans_eq ?_
  unfold Marks.raw rate
  simp only [sq,←Real.rpow_add np]
  congr 1
  ring

include nn rp qp in
theorem reduce (b : size r ^ 2 * M ≤ price F N r * (mass F N n τ r q*M₁*C^N) *
      (2*CutVisits.rate n τ ((n:ℝ)^τ*r) Q U))
    (eq : r = raw n ξ) (Qn : 0 ≤ Q) (ratio : Q ≤ q * (n:ℝ)^ρ)
    (mult : multiplier U ((n:ℝ)^τ * r) ≤ (n:ℝ)^ω) :
    M ≤ pay F N C * power n (rate τ ξ ρ ω) * M₁ := by
  rw [total rp qp] at b
  apply (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 2 (measure_closedBall_pos volume (0:PhasePoint) rp).ne')
    (ENNReal.pow_ne_top measure_closedBall_lt_top.ne)).mp
  refine b.trans (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right ?_ _) _) _)
  rw [eq] at mult ⊢
  exact fee_le nn qp Qn ratio mult

end
end CoulombR12.CutRate
