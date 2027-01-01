import CoulombR12.CutRate.Calculate

/-! Factor the conditional price before summing model indices. -/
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

include rp qp in
theorem total (M₁ C : ℝ≥0∞) :
    price F N r * (mass F N n τ r q*M₁*C^N) *
      (2*CutVisits.rate n τ ((n:ℝ)^τ*r) Q U) =
    size r ^ 2 * (pay F N C * ENNReal.ofReal (fee n τ r q Q U)*M₁) := by
  have lp := zero_lt_one.trans_le (RootMove.large F (N+1))
  have pp : 0 < pad F N := by linarith [pad_big F N]
  have vp := unitBallVolumeR3_pos
  have t := congrArg ENNReal.ofReal
    (calc_real (n:=n) (F:=F) (N:=N) (U:=U) (r:=r) (Q:=Q) (τ:=τ) qp)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (show 0 ≤ (unitBallVolumeR3^2*r^6)^2 by positivity),
    ENNReal.ofReal_mul (positive F N).le,ENNReal.ofReal_pow (show 0 ≤ unitBallVolumeR3^2*r^6 by positivity)] at t
  unfold CutAverage.price CutControl.mass CutVisits.rate pay
  rw [CutWindow.size (by positivity),CutWindow.size rp]
  calc
    _ = (ENNReal.ofReal (unitBallVolumeR3^2*((RootMove.step F (N+1)+1)*r)^6) *
        ENNReal.ofReal ((n:ℝ)^(3*τ)*((pad F N*r)^4/q^2)) *
        (2*ENNReal.ofReal ((n:ℝ)^τ*Q^2*((n:ℝ)^τ*r)^4*multiplier U ((n:ℝ)^τ*r)))) *
        (M₁*C^N) := by ring
    _ = _ := by rw [t];ring

end
end CoulombR12.CutRate
