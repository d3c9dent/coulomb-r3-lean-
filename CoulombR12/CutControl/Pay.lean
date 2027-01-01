import CoulombR12.CutControl.Wide

/-! Conditional cost of one cut pin at fixed endpoints, all other readings held fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutControl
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
    (rp : 0 < r)

open FirstEquality (power power_le power_plus)
variable {cal : Calibration F.base} {A : Graph.Settings} {τ : ℝ} {E : Set RoughPin}
    {L : Volume.Shell a₀.q}
    (bd : CutWindow.Budget F w A n τ) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (plain : ∀ j ∈ internal a₀, ¬tagged a₀.F a₀.q j ∧ ¬paired a₀.q j)
    (good : i < d₀.len)

def mass (F : FlowData a σ) (N n : ℕ) (τ r q : ℝ) :=
  ENNReal.ofReal ((n:ℝ)^(3*τ)*((pad F N*r)^4/q^2))

def Allowed (F : FlowData a σ) (a₀ : Route w H) (V : Fin n → Force σ) (j : Ed a₀.q)
    (q : ℝ) := ((V (tip a₀ j)).cost+(V (foot a₀ j)).cost)*growth F.toDensity ≤ q/8

def Large (u : RoughPin) (r q : ℝ) := q ≤ max r ‖(pre u).2‖

include rp bd vp vl plain good in
theorem charge (qp : 0 < q) (allow : Allowed F a₀ V (edge d₀ i) q)
    (obs : ∀ u ∈ E, Large u r q ∧
      ∃ X, Fits F d₀ V X r (update g (edge d₀ i) u) z) (L : Volume.Shell a₀.q) :
    laws w cal A v L a₀.F (edge d₀ i) E ≤ mass F N n τ r q := by
  rcases E.eq_empty_or_nonempty with e|⟨p,h⟩
  · rw [e,measure_empty];exact bot_le
  obtain ⟨X,a⟩ := (obs p h).2
  have s := plain _ (CutPath.mem d₀ good)
  have cp := mul_pos (by linarith [pad_big F N] : 0 < pad F N) rp
  have d (u) (e : u ∈ E) : Close F.toDensity (V (tip a₀ (edge d₀ i))) (V (foot a₀ (edge d₀ i)))
      (X (tip a₀ (edge d₀ i))) (X (foot a₀ (edge d₀ i))) (pad F N*r) u := by
    obtain ⟨Y,b⟩ := (obs u e).2
    have eq : Common d₀ (update g (edge d₀ i) p) (update g (edge d₀ i) u) i (i+1) := by
      intro l t m
      have ne : edge d₀ l ≠ edge d₀ i := fun e => (show l ≠ i by omega) (CutPath.unique d₀ t good e)
      rw [update_of_ne ne,update_of_ne ne]
    have r := wide a b good eq
    dsimp only at r
    rwa [update_self] at r
  by_cases c : q ≤ r
  · refine (CutWindow.any_scale cp vp vl s.1 s.2 bd d L).trans (ENNReal.ofReal_le_ofReal ?_)
    have m := bd.add
    have nn : 0 ≤ (n:ℝ) := by positivity
    have k : q ≤ pad F N*r :=
      c.trans (le_mul_of_one_le_left rp.le (by linarith [pad_big F N]))
    rw [mul_comm (3:ℝ) τ,Real.rpow_mul nn,Real.rpow_ofNat]
    have y := pow_le_pow_left₀ qp.le k 2
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left y (by positivity :
      0 ≤ (n:ℝ)^τ*(pad F N*r)^2)).trans ?_
    rw [mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith : 1 ≤ (n:ℝ)^τ)
      (by decide : (3:ℕ) ≠ 0)) (by positivity)
  exact CutWindow.cut qp cp vp vl s.1 s.2 bd allow d (fun u e =>
    (le_max_iff.mp (obs u e).1).resolve_left c) L

end
end CoulombR12.CutControl
