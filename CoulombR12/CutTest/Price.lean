import CoulombR12.CutTest.Event

/-! Cost with an optional second reading. It may also be the reading determining the fixed force. -/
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

def Extra (ν : Ed a₀.q → Measure RoughPin) (M₁ : ℝ≥0∞)
    (F : FlowData a σ) (d₀ : Line a₀ N) (V : Fin n → Force σ) (f : Chart a₀)
    (r q : ℝ) (i : ℕ) (hi : i < d₀.len)
    (s₀ : Set B) (record : B → Space a₀) (initial : B → Fin n → PhasePoint) :=
  M₁ = 1 ∨ ∃ j₂ ∈ internal a₀, j₂ ≠ edge d₀ i ∧ ∀ z,
    Outer ν (edge d₀ i) j₂ M₁ (row (pick F d₀ V f r q i hi s₀ record initial)
      record initial d₀ r z)

include bd win live allow ms mr mi in
theorem price (L : Volume.Shell a₀.q)
    (ext : Extra (laws w cal A v L a₀.F) M₁ F d₀ V f (raw n ξ) q i good s₀ record initial) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀)
      (event F S d₀ V U f τ (raw n ξ) q Q i good s₀ record initial) ≤
      cost F w A N * power n (rate τ ξ ρ ω) * M₁ := by
  have np := zero_lt_one.trans bd.nn
  have rp : 0 < raw n ξ := by unfold Marks.raw;positivity
  have Qp := lt_of_lt_of_le (show 0 < (n:ℝ)^τ * raw n ξ by positivity) win.pu
  refine CutRate.charge (F:=F) (f:=f) (C:=limit F w A) bd.nn.le rp win.qp
    (fun _ h => h.2.2.2) (pick_meas ms mr mi) mr mi (CutVisits.measurable ..)
    ?_ U (CutVisits.price bd.endpt win.cost Qp win.qu win.pl win.pu)
    rfl Qp.le win.ratio win.mult
  intro z
  let t := pick F d₀ V f (raw n ξ) q i good s₀ record initial
  have pt : Point (laws w cal A v L a₀.F) (edge d₀ i) (mass F N n τ (raw n ξ) q)
      (row t record initial d₀ (raw n ξ) z) :=
    CutMarginal.point (s₀:=t) (initial:=initial) (record:=record) bd.first live.vp live.vl live.off good rp win.qp allow
      (fun _ h => h.2.1) (fun _ h => h.2.2.1) L z
  have h : 1 ≤ limit F w A := Stamped.cap_pos w F.base A
  rcases ext with e|⟨k,m,l,y⟩
  · rw [e,mul_one]
    exact CutMarginal.one live.cn h (total bd live L) (CutPath.mem d₀ good) pt
  exact CutMarginal.two live.cn h (total bd live L) (CutPath.mem d₀ good) m l pt (y z)

end
end CoulombR12.CutTest
