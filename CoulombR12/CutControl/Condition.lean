import CoulombR12.CutControl.Scale

/-! Condition on both endpoints and propagate inward on both sides of a contiguous cut. -/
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

def ends (d₀ : Line a₀ N) (X : Fin n → PhasePoint) :=
  (X (vertex d₀ 0),X (vertex d₀ d₀.len))

def Fits (F : FlowData a σ) (d₀ : Line a₀ N) (V : Fin n → Force σ)
    (X : Fin n → PhasePoint) (r : ℝ) (g : Ed a₀.q → RoughPin) (z : PhasePoint × PhasePoint) :=
  Aligned F a₀ V X r g ∧ dist z (ends d₀ X) ≤ r

def Common (d₀ : Line a₀ N) (g g' : Ed a₀.q → RoughPin) (m l : ℕ) :=
  ∀ i < d₀.len, i < m ∨ l ≤ i → g (edge d₀ i) = g' (edge d₀ i)

variable (ag : Fits F d₀ V X r g z) (ag' : Fits F d₀ V Y r g' z)
    (agree : Common d₀ g g' m l)
include ag ag' agree

lemma left (u : m ≤ d₀.len) : dist (X (vertex d₀ m)) (Y (vertex d₀ m)) ≤ boost F m * r := by
  induction m with
  | zero =>
    have h := (dist_triangle_left ..).trans (add_le_add ag.2 ag'.2)
    rw [Prod.dist_eq] at h
    rw [boost,two_mul]
    exact (max_le_iff.mp h).1
  | succ m ih =>
    refine next ag.1 ag'.1 (CutPath.mem d₀ u) (agree m u (.inl (by omega)))
      (CutPath.label_eq d₀ u) (ih ?_ (by omega))
    exact fun i j b => agree i j (by omega)

lemma right (u : l ≤ d₀.len) :
    dist (X (vertex d₀ l)) (Y (vertex d₀ l)) ≤ boost F (d₀.len-l) * r := by
  induction u using Nat.decreasingInduction with
  | self =>
    have h := (dist_triangle_left ..).trans (add_le_add ag.2 ag'.2)
    rw [Prod.dist_eq] at h
    rw [Nat.sub_self,boost,two_mul]
    exact (max_le_iff.mp h).2
  | of_succ l h ih =>
    rw [show d₀.len-l = d₀.len-(l+1)+1 by omega]
    refine next ag.1 ag'.1 (CutPath.mem d₀ h) (agree l h (.inr le_rfl))
      ((CutPath.label_eq d₀ h).trans (Sym2.eq_swap ..)) (ih ?_)
    exact fun i j b => agree i j (by omega)

lemma sides (h : m ≤ d₀.len) (u : l ≤ d₀.len) :
    dist (X (vertex d₀ m)) (Y (vertex d₀ m)) ≤ boost F N * r ∧
    dist (X (vertex d₀ l)) (Y (vertex d₀ l)) ≤ boost F N * r := by
  have p : 0 ≤ r := dist_nonneg.trans ag.2
  exact ⟨(left ag ag' agree h).trans (mul_le_mul_of_nonneg_right (inc F (h.trans d₀.bound)) p),
    (right ag ag' agree u).trans (mul_le_mul_of_nonneg_right (inc F ((Nat.sub_le _ _).trans d₀.bound)) p)⟩

end
end CoulombR12.CutControl
