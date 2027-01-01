import CoulombR12.CutCorner.Corner

/-! Propagate initial closeness to the entire common interval at the triangle scale. -/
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

def Fee (F : FlowData a σ) (w : Coordinates.Range) (N n : ℕ) :=
  (2*errorFee F w+growth F.toDensity*CutControl.boost F N)*boxScaleP0 n μ₀ ≤ sharp n

lemma fee (F : FlowData a σ) (w : Coordinates.Range) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fee F w N n := by
  have g : 0 < (0.0002:ℝ)-3*μ₀ := by norm_num [μ₀,Tree.d₀,Fan.η]
  filter_upwards [Returns.Subpower.const
    (2*errorFee F w+growth F.toDensity*CutControl.boost F N) _ g,eventually_gt_atTop 0] with n h p
  have np : 0 < (n:ℝ) := by exact_mod_cast p
  unfold Fee
  refine (mul_le_mul_of_nonneg_right h (boxScaleP0_pos np).le).trans_eq ?_
  rw [boxScaleP0,←Real.rpow_add np,←Real.rpow_add np,sharp]
  congr 1
  ring

variable (aa : Fee F w N n)
    (u₁ : Restore.Actual F.base P) (u₂ : Restore.Actual F.base P')
    (e₁ : Smooth F w P i₀ (boxScaleP0 n μ₀))
    (e₂ : Smooth F w P' i₀ (boxScaleP0 n μ₀))
    (dd : dist (history P 0 i₀) (history P' 0 i₀) ≤ CutControl.boost F N*CutFree.radius n μ₀)
    (nn : 1 ≤ (n:ℝ))

include aa u₁ e₁ e₂ dd nn in
lemma follow : Near P P' i₀ (sharp n) := by
  intro t ht
  have h : t ∈ Icc 0 P.t₁ := ⟨ht.1,ht.2.trans (min_le_left ..)⟩
  have h' : t ∈ Icc 0 P'.t₁ := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
  have d := (0 : Force σ).dist_go F.toDensity F.origin
    (show t ∈ Icc 0 σ from ⟨h.1,h.2.trans u₁.stop⟩) (history P 0 i₀) (history P' 0 i₀)
  rw [Force.zero_go] at d
  have p : CutFree.radius n μ₀ ≤ boxScaleP0 n μ₀ := by
    rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn)]
    exact Real.rpow_le_rpow_of_exponent_le nn
      (by unfold base;linarith only [scales.2.1,scales.2.2])
  have b : 0 ≤ CutControl.boost F N := by linarith [CutControl.big F N]
  have k := d.trans (mul_le_mul_of_nonneg_left
    (dd.trans (mul_le_mul_of_nonneg_left p b)) (growth_pos _).le)
  have v := e₂ t h'
  rw [dist_comm] at v
  unfold VelocityPath.gap
  refine (dist_triangle ..).trans (le_trans
    (add_le_add (e₁ t h) ((dist_triangle ..).trans (add_le_add k v))) ?_)
  exact le_trans (le_of_eq (by unfold Returns.growth;ring)) aa

end
end CoulombR12.CutCorner
