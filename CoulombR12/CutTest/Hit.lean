import CoulombR12.CutTest.Price

/-! Membership from actual data and both visits, before projection to the inner reading. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutTest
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

variable (bd : Budget F S w A n N D τ)
    (win : Window n U D τ ξ q Q ρ ω)
    (live : Plain a₀ N v) (allow : Allowed F a₀ V (edge d₀ i) q)
    (ms : MeasurableSet s₀) (mr : Measurable record) (mi : Measurable initial)

include bd win in
omit [MeasurableSpace B] [StandardBorelSpace B] in
theorem hit {h : B} (src : h ∈ s₀) (u : initial h = history P 0)
    (a : DataAt F a₀ P V v (raw n ξ) (record h))
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (model : Model d₀ V U)
    (path : RootMove.controls F V a₀ v (d₀.f 0).val (N+1) f)
    (enter : DoubleVisit.Twice P (vertex d₀ 0) (vertex d₀ d₀.len)
      (cell σ F.base.L0) (raw n ξ))
    (lim : D ≤ Q ∨ CutControl.gap₀ d₀ (history P 0)+2*raw n ξ ≤ Q)
    (large : Large ((record h).2 ⟨edge d₀ i,CutPath.mem d₀ good⟩) (raw n ξ) q) :
    record h ∈ event F S d₀ V U f τ (raw n ξ) q Q i good s₀ record initial := by
  have room : 2*(growth F.toDensity*raw n ξ+raw n ξ)+raw n ξ ≤ (n:ℝ)^τ*raw n ξ :=
    (by ring : 2*(growth F.toDensity*raw n ξ+raw n ξ)+raw n ξ = (2*(growth F.toDensity+1)+1)*raw n ξ).le.trans
      (mul_le_mul_of_nonneg_right bd.room a.pos)
  refine ⟨h,⟨⟨src,?_,large,?_⟩,?_⟩,rfl⟩
  · rw [u]
    exact CutMarginal.matchesAll_of a
  · rw [u]
    exact path a
  rw [u]
  intro z e
  exact CutVisits.all bd.endpt start win.cool room a model enter lim e

end
end CoulombR12.CutTest
