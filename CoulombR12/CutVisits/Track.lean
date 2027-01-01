import CoulombR12.CutVisits.Zone

/-! Perturb both initial phases freely while keeping two separated visits. -/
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

include act in
lemma track (first : dist z.1 (history P 0 i₀) ≤ r)
    (second : dist z.2 (history P 0 l₀) ≤ r)
    (path : Follows F P i₀ U r) (free : Follows F P l₀ 0 r)
    (ht : t ∈ Icc 0 P.t₁) :
    Returns.Chart.gap F.toDensity U 0 z t ≤ 2*(growth F.toDensity*r+r)+P.r i₀ l₀ t := by
  have a := DoubleVisit.propagated act path ht first
  have b := DoubleVisit.propagated act free ht second
  rw [dist_comm] at b
  have h : dist (history P t i₀).1 (history P t l₀).1 = P.r i₀ l₀ t := dist_eq_norm ..
  rw [show 2*(growth F.toDensity*r+r)+P.r i₀ l₀ t =
    (growth F.toDensity*r+r+P.r i₀ l₀ t)+(growth F.toDensity*r+r) by ring]
  exact (dist_triangle _ (history P t l₀).1 _).trans (add_le_add
    ((dist_triangle _ (history P t i₀).1 _).trans (add_le_add
      ((le_max_left ..).trans a) h.le)) ((le_max_left ..).trans b))

include price₀ start act cool room in
lemma inside (first : dist z.1 (history P 0 i₀) ≤ r)
    (second : dist z.2 (history P 0 l₀) ≤ r)
    (path : Follows F P i₀ U r) (free : Follows F P l₀ 0 r)
    (enter : Twice P i₀ l₀ (cell σ F.base.L0) r)
    (lim : D ≤ Q ∨ dist (history P 0 i₀) (history P 0 l₀)+2*r ≤ Q) :
    z ∈ reach F S n τ p Q U := by
  have x : z.1 ∈ nearby F S τ n := ⟨_,start i₀,first.trans cool⟩
  have y : z.2 ∈ nearby F S τ n := ⟨_,start l₀,second.trans cool⟩
  obtain ⟨t,e,u,m,d,v,k⟩ := enter
  have j (s) (h : s ∈ Icc 0 P.t₁) : s ∈ Icc 0 σ := ⟨h.1,h.2.trans act.stop⟩
  refine ⟨x,y,⟨0,F.origin,?_⟩,u,j u m,t,j t e,d,
    (track act first second path free m).trans ((add_le_add le_rfl k).trans room),
    (track act first second path free e).trans ((add_le_add le_rfl v).trans room)⟩
  rw [Force.go_self _ _ F.origin,Density.move_self _ F.origin]
  rcases lim with l|l
  · exact (price₀.size _ x _ y).trans l
  exact (dist_triangle _ (history P 0 i₀) _).trans ((add_le_add first
    ((dist_triangle_right ..).trans (add_le_add le_rfl second))).trans (by linarith))

end
end CoulombR12.CutVisits
