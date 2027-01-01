import CoulombR12.CutMarginal.Known

/-! Cancel two six-dimensional smoothing volumes against the root and path integrals. -/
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

def cost (F : FlowData a σ) (N : ℕ) :=
  ((RootMove.step F (N+1)+1)^6 * (pad F N)^4 * 2) / unitBallVolumeR3^2

lemma positive (F : FlowData a σ) (N : ℕ) : 0 < cost F N := by
  have t := zero_lt_one.trans_le (RootMove.large F (N+1))
  have l : 0 < pad F N := by linarith [pad_big F N]
  unfold cost
  positivity [unitBallVolumeR3_pos]

def pay (F : FlowData a σ) (N : ℕ) (C : ℝ≥0∞) := ENNReal.ofReal (cost F N)*C^N

def fee (n : ℕ) (τ r q Q : ℝ) (U : Force σ) :=
  (n:ℝ)^(8*τ)*r^2*(Q/q)^2*multiplier U ((n:ℝ)^τ*r)

include nn rp qp Qp in
lemma positive_fee : 0 < fee n τ r q Q U := by
  have np := zero_lt_one.trans_le nn
  have mp := multiplier_pos U (show 0 < (n:ℝ)^τ*r by positivity)
  unfold fee
  positivity

include qp in
lemma calc_real :
    (unitBallVolumeR3^2*((RootMove.step F (N+1)+1)*r)^6) *
      ((n:ℝ)^(3*τ)*((pad F N*r)^4/q^2)) *
      (2*((n:ℝ)^τ*Q^2*((n:ℝ)^τ*r)^4*multiplier U ((n:ℝ)^τ*r))) =
    (unitBallVolumeR3^2*r^6)^2 * (cost F N * fee n τ r q Q U) := by
  have un := unitBallVolumeR3_pos
  unfold cost fee
  rw [mul_comm (3:ℝ) τ,Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_ofNat,
    mul_comm (8:ℝ) τ,Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_ofNat]
  field_simp

end
end CoulombR12.CutRate
