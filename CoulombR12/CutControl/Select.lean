import CoulombR12.CutControl.Pay

/-! The unforced endpoint gap guarantees a large translation somewhere on the path. -/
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

def gap₀ (d₀ : Line a₀ N) (X : Fin n → PhasePoint) :=
  dist (X (vertex d₀ 0)) (X (vertex d₀ d₀.len))

def widen (F : FlowData a σ) (N : ℕ) := 10*(N+1:ℝ)*growth F.toDensity

lemma wpos (F : FlowData a σ) (N : ℕ) : 1 ≤ widen F N := by
  have h := growth_one F.toDensity F.origin.2
  unfold widen
  nlinarith [Nat.cast_nonneg (α:=ℝ) N]

lemma segment (h : Aligned F a₀ 0 X r g) (u : i < d₀.len) :
    dist (X (vertex d₀ i)) (X (vertex d₀ (i+1))) ≤
      growth F.toDensity * (‖(pre (g (edge d₀ i))).2‖ + 6*r) := by
  let j := edge d₀ i
  have a := h j (CutPath.mem d₀ u)
  have s : pin (g j).1 ∈ Icc 0 σ := ⟨le_max_right ..,max_le a.2.1 F.origin.2⟩
  have b : dist (X (tip a₀ j)) (X (foot a₀ j)) ≤
      growth F.toDensity * (‖(pre (g j)).2‖ + 6*r) := by
    have w := (0 : Force σ).dist_go F.toDensity s F.origin
      ((0 : Force σ).go F.toDensity 0 (pin (g j).1) (X (tip a₀ j)))
      ((0 : Force σ).go F.toDensity 0 (pin (g j).1) (X (foot a₀ j)))
    rw [Force.go_comp _ _ F.origin s F.origin,Force.go_comp _ _ F.origin s F.origin,
      Force.go_self _ _ F.origin,Force.go_self _ _ F.origin] at w
    refine w.trans (mul_le_mul_of_nonneg_left ?_ (growth_pos _).le)
    rw [dist_eq_norm]
    exact norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le a.2.2)
  have e : s(tip a₀ j,foot a₀ j) = s(vertex d₀ i,vertex d₀ (i+1)) :=
    (RepeatPins.names ..).symm.trans (CutPath.label_eq d₀ u)
  rcases Sym2.eq_iff.mp e with t|t
  · rwa [t.1,t.2] at b
  rwa [t.1,t.2,dist_comm] at b

include rp in
theorem select (h : Aligned F a₀ 0 X r g)
    (u : q ≤ r ∨ widen F N*q ≤ gap₀ d₀ X) :
    ∃ i < d₀.len, Large (g (edge d₀ i)) r q := by
  by_contra! m
  have a (i) (p : i < d₀.len) : max r ‖(pre (g (edge d₀ i))).2‖ < q :=
    lt_of_not_ge (m i p)
  have l : r < q := (le_max_left ..).trans_lt (a 0 (by linarith [d₀.two]))
  have b := u.resolve_left l.not_ge
  let K := growth F.toDensity * (7*q)
  have c (i) (p : i ≤ d₀.len) :
      dist (X (vertex d₀ 0)) (X (vertex d₀ i)) ≤ i*K := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z := segment h (d₀:=d₀) (i:=i) p
      have k := z.trans (mul_le_mul_of_nonneg_left (show _ ≤ 7*q by
        linarith only [l,(le_max_right ..).trans_lt (a i p)]) (growth_pos _).le)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (dist_triangle ..).trans (add_le_add (ih (by omega)) k)
  have t := b.trans (c _ le_rfl)
  have y := growth_pos F.toDensity
  have qp := rp.trans l
  have z := t.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d₀.bound)
    (show 0 ≤ K by unfold K; positivity))
  unfold widen K at z
  have p := mul_pos y qp
  linarith only [z,p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) p.le]

end
end CoulombR12.CutControl
