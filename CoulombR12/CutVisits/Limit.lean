import CoulombR12.CutVisits.Hit

/-! Account for the extra endpoint error at a grid point and at saturation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutVisits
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

open Returns (Weights Threshold Buffered)
open Returns.Chart (visitsTwo Twin multiplier multiplier_pos)
open OrdinaryCost (nearby)
open CutControl (gap₀ Aligned ends Large)
open DoubleVisit (Twice)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {U : Force σ} {D Q τ p : ℝ} {o : Bool}

open CutControl (widen)
variable (nn : 1 ≤ (n:ℝ))
include nn in
theorem ceiling (rp : 0 < r) (lr : r ≤ q)
    (b₁ : D ≤ (n:ℝ)^τ) (b₂ : widen F N+2 ≤ (n:ℝ)^τ)
    (h : 1 ≤ q*(n:ℝ)^τ ∨ gap₀ d₀ X ≤ widen F N*(q*(n:ℝ)^τ)) :
    D ≤ total n D τ q ∨ gap₀ d₀ X+2*r ≤ total n D τ q := by
  have np := zero_lt_one.trans_le nn
  have big : 1 ≤ (n:ℝ)^τ := by linarith [CutControl.wpos F N]
  have k := lr.trans (le_mul_of_one_le_right (rp.le.trans lr) big)
  unfold total
  rw [two_mul,Real.rpow_add np,← mul_assoc]
  rcases le_total D (q*(n:ℝ)^τ*(n:ℝ)^τ) with a|a
  · exact Or.inl (le_min le_rfl a)
  rw [min_eq_right a]
  rcases h with t|t
  · exact Or.inl (b₁.trans (le_mul_of_one_le_left (by positivity) t))
  right
  have e := mul_le_mul_of_nonneg_right b₂ (rp.le.trans k)
  linarith only [e,t,k]

end
end CoulombR12.CutVisits
