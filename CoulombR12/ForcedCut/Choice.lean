import CoulombR12.ForcedCut.Range

/-! Extract the force acting at one endpoint and check the cut scale along the whole path. -/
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

def choose (d₀ : Line a₀ N) (V : Fin n → Force σ) :=
  if V (vertex d₀ 0) = 0 then V (vertex d₀ d₀.len) else V (vertex d₀ 0)

lemma model_at (a : V (vertex d₀ 0) = 0 ∨ V (vertex d₀ d₀.len) = 0) :
    Model d₀ V (choose d₀ V) := by
  unfold choose
  split
  · exact Or.inr ⟨by assumption,rfl⟩
  exact Or.inl ⟨rfl,a.resolve_left (by assumption)⟩

include prices in
lemma cost (h : ℕ) (d₀ : Line a₀ N) :
    (choose d₀ (model h)).cost ≤ raw n (δ/2+6*τ) := by
  unfold choose
  split <;> exact prices h _

include bd small hi prices in
lemma allow (h : ℕ) (j : Ed a₀.q) :
    Allowed F a₀ (model h) j (scale₀ n) := by
  have np := zero_lt_one.trans bd.nn
  have tp := bd.tp
  have y : 8 * (2 * growth F.toDensity) ≤ (n:ℝ)^τ * (n:ℝ)^τ := by
    exact mul_le_mul (by linarith only [bd.first.add]) (by linarith only [bd.room])
      (by positivity [growth_pos F.toDensity]) (by positivity)
  have p : 0 ≤ raw n (δ/2+6*τ) := (Real.rpow_pos_of_pos np _).le
  unfold Allowed
  apply (mul_le_mul_of_nonneg_right (add_le_add (prices h _) (prices h _))
    (growth_pos _).le).trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine le_trans (le_of_eq (show _ = 8*(2*growth F.toDensity)*raw n (δ/2+6*τ) by ring))
    ((mul_le_mul_of_nonneg_right y p).trans ?_)
  rw [Marks.raw,←Real.rpow_add np,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le bd.nn.le (by linarith only [hi,small,scales.2.1])

end
end CoulombR12.ForcedCut
