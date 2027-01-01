import CoulombR12.CutVisits.Track

/-! All simultaneous endpoint perturbations belong to the same measured event. -/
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

variable (price₀ : Bound F S n D τ)
    (act : Restore.Actual F.base P)
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (cool : r ≤ (n:ℝ)^(-τ))
    (room : 2*(growth F.toDensity*r+r)+r ≤ p)

include price₀ start cool room in
theorem all (a : DataAt F a₀ P V v r b)
    (mdl : Model d₀ V U)
    (enter : Twice P (vertex d₀ 0) (vertex d₀ d₀.len) (cell σ F.base.L0) r)
    (lim : D ≤ Q ∨ gap₀ d₀ (history P 0)+2*r ≤ Q)
    (e : dist z (ends d₀ (history P 0)) ≤ r) :
    z ∈ target F S n τ p Q U := by
  apply subset_toMeasurable
  rw [Prod.dist_eq] at e
  obtain ⟨x,y⟩ := max_le_iff.mp e
  have l : Follows F P (vertex d₀ 0) (V (vertex d₀ 0)) r :=
    a.near _ (d₀.f 0).property
  have t : Follows F P (vertex d₀ d₀.len) (V (vertex d₀ d₀.len)) r :=
    a.near _ (d₀.f d₀.len).property
  rcases mdl with ⟨u,f⟩|⟨u,f⟩
  · rw [u] at l
    rw [f] at t
    exact Or.inl (inside price₀ a.actual start cool room x y l t enter lim)
  rw [u] at l
  rw [f] at t
  refine Or.inr (inside (z:=z.swap) price₀ a.actual start cool room y x t l (reverse enter) ?_)
  rwa [dist_comm]

def total (n : ℕ) (D τ q : ℝ) := min D (q*(n:ℝ)^(2*τ))

variable (nn : 1 ≤ (n:ℝ)) (tp : 0 < τ)

include nn tp price₀ cool in
theorem range (rp : 0 < r) (lr : r ≤ q) : (n:ℝ)^τ*r ≤ total n D τ q := by
  have np := zero_lt_one.trans_le nn
  apply le_min
  · refine (mul_le_mul_of_nonneg_left cool (Real.rpow_pos_of_pos np _).le).trans ?_
    rw [← Real.rpow_add np,add_neg_cancel,Real.rpow_zero]
    exact price₀.one
  rw [mul_comm _ r]
  exact mul_le_mul lr (Real.rpow_le_rpow_of_exponent_le nn (by linarith)) (by positivity)
    (rp.le.trans lr)

end
end CoulombR12.CutVisits
