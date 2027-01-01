import CoulombR12.CutRate.Charge

/-! Uniform constants and scales for a fixed model of the omitted chord. -/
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

def limit (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) :=
  ENNReal.ofReal (Volume.ceiling w F.base A)

def cost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (N : ℕ) :=
  pay F N (limit F w A)

structure Budget (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (n N : ℕ) (D τ : ℝ) : Prop where
  nn : 1 < (n:ℝ)
  tp : 0 < τ
  first : CutWindow.Budget F w A n τ
  endpt : Bound F S n D τ
  big : D ≤ (n:ℝ)^τ
  wide : CutControl.widen F N+2 ≤ (n:ℝ)^τ
  room : 2*(growth F.toDensity+1)+1 ≤ (n:ℝ)^τ

structure Window (n : ℕ) (U : Force σ) (D τ ξ q Q ρ ω : ℝ) : Prop where
  qp : 0 < q
  cool : raw n ξ ≤ (n:ℝ)^(-τ)
  pl : (n:ℝ)^(-(1:ℝ)) ≤ (n:ℝ)^τ * raw n ξ
  pu : (n:ℝ)^τ * raw n ξ ≤ Q
  qu : Q ≤ D
  cost : U.cost ≤ Q
  ratio : Q ≤ q * (n:ℝ)^ρ
  mult : multiplier U ((n:ℝ)^τ * raw n ξ) ≤ (n:ℝ)^ω

structure Plain (a₀ : Route w H) (N : ℕ) (v : ℝ) : Prop where
  cn : (internal a₀).card ≤ N
  vp : 0 ≤ v
  vl : v ≤ 1/18
  off : ∀ j ∈ internal a₀, ¬tagged a₀.F a₀.q j ∧ ¬paired a₀.q j

lemma total (bd : Budget F S w A n N D τ) (live : Plain a₀ N v) (L : Volume.Shell a₀.q) :
    ∀ j ∈ internal a₀, laws w cal A v L a₀.F j univ ≤ limit F w A := by
  intro j m
  obtain ⟨u,e⟩ := live.off j m
  rw [Volume.price_eq _ _ _ _ _ _ _ e,ite_eq_right u,one_smul]
  exact (bd.first.fees.control _ live.vp live.vl _).mass

theorem budget (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (N : ℕ)
    (h : Returns.returnCondition W F.toDensity) (tp : 0 < τ) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, Budget F S w A n N D τ := by
  obtain ⟨D,b⟩ := CutVisits.bound F S h tp
  refine ⟨D,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    CutWindow.budget F w A tp,b,Returns.Subpower.const D τ tp,
    Returns.Subpower.const (CutControl.widen F N+2) τ tp,
    Returns.Subpower.const (2*(growth F.toDensity+1)+1) τ tp] with n x f m y z t
  exact ⟨x,tp,f,m,y,z,t⟩

end
end CoulombR12.CutTest
