import CoulombR12.SmallSource.Trace

/-! The path cut and a neighbouring reading form a corner with three distinct vertices. -/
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

structure Corner (d₀ : Line a₀ N) (i : Fin d₀.len) where
  l : Fin d₀.len
  hub : ℕ
  x : ℕ
  y : ℕ
  whereAt : (l.val+1 = i.val ∧ hub = i.val ∧ x = l.val ∧ y = i.val+1) ∨
    (i.val+1 = l.val ∧ hub = l.val ∧ x = l.val+1 ∧ y = i.val)

lemma corner (d₀ : Line a₀ N) (i : Fin d₀.len) : Nonempty (Corner d₀ i) := by
  obtain ⟨l,h,g|g⟩ := CutPath.neighbour d₀ i.isLt
  · exact ⟨⟨⟨l,h⟩,i.val,l,i.val+1,Or.inl ⟨g,rfl,rfl,rfl⟩⟩⟩
  exact ⟨⟨⟨l,h⟩,l,l+1,i.val,Or.inr ⟨g,rfl,rfl,rfl⟩⟩⟩

variable (c₀ : Corner d₀ i₃)

lemma labels :
    label a₀.q (edge d₀ c₀.l.val) = s(vertex d₀ c₀.hub,vertex d₀ c₀.x) ∧
    label a₀.q (edge d₀ i₃.val) = s(vertex d₀ c₀.hub,vertex d₀ c₀.y) := by
  rw [CutPath.label_eq d₀ c₀.l.isLt,CutPath.label_eq d₀ i₃.isLt]
  rcases c₀.whereAt with ⟨e,h,x,y⟩|⟨e,h,x,y⟩
  · rw [h,x,y,e]
    exact ⟨Sym2.eq_swap,rfl⟩
  rw [h,x,y,e]
  exact ⟨rfl,Sym2.eq_swap⟩

lemma different :
    vertex d₀ c₀.hub ≠ vertex d₀ c₀.x ∧ vertex d₀ c₀.hub ≠ vertex d₀ c₀.y ∧
    vertex d₀ c₀.x ≠ vertex d₀ c₀.y := by
  have := c₀.whereAt
  refine ⟨CutPath.ne d₀ ?_ ?_ ?_,CutPath.ne d₀ ?_ ?_ ?_,CutPath.ne d₀ ?_ ?_ ?_⟩ <;> omega

lemma other : edge d₀ c₀.l.val ≠ edge d₀ i₃.val := by
  intro e
  have h := CutPath.unique d₀ c₀.l.isLt i₃.isLt e
  have := c₀.whereAt
  omega

end
end CoulombR12.CutCorner
