import CoulombR12.CutControl.Condition

/-! All compatible readings lie in one tube at fixed endpoints and fixed remaining pins. -/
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

def pad (F : FlowData a σ) (N : ℕ) := 6+2*growth F.toDensity*boost F N

lemma pad_big (F : FlowData a σ) (N : ℕ) : 6 ≤ pad F N := by
  have b := big F N
  have h := growth_pos F.toDensity
  unfold pad
  exact le_add_of_nonneg_right (by positivity)

lemma swap_ends (u : i < d₀.len)
    (c : dist (X (vertex d₀ i)) (Y (vertex d₀ i)) ≤ q)
    (e : dist (X (vertex d₀ (i+1))) (Y (vertex d₀ (i+1))) ≤ q) :
    let j := edge d₀ i
    dist (X (tip a₀ j)) (Y (tip a₀ j)) ≤ q ∧ dist (X (foot a₀ j)) (Y (foot a₀ j)) ≤ q := by
  have h : s(tip a₀ (edge d₀ i),foot a₀ (edge d₀ i)) = s(vertex d₀ i,vertex d₀ (i+1)) :=
    (RepeatPins.names ..).symm.trans (CutPath.label_eq d₀ u)
  dsimp only
  rcases Sym2.eq_iff.mp h with a|a
  · rw [a.1,a.2]; exact ⟨c,e⟩
  rw [a.1,a.2]; exact ⟨e,c⟩

lemma wide (a : Fits F d₀ V X r g z) (a' : Fits F d₀ V Y r g' z) (u : i < d₀.len)
    (agree : Common d₀ g g' i (i+1)) :
    let j := edge d₀ i
    Close F.toDensity (V (tip a₀ j)) (V (foot a₀ j)) (X (tip a₀ j)) (X (foot a₀ j))
      (pad F N * r) (g' j) := by
  have t := sides a a' agree u.le u
  obtain ⟨h,e⟩ := swap_ends u t.1 t.2
  have b := a'.1 _ (CutPath.mem d₀ u)
  have p := growth_pos F.toDensity
  let j := edge d₀ i
  have s : pin (g' j).1 ∈ Icc 0 σ := ⟨le_max_right ..,max_le b.2.1 F.origin.2⟩
  have l (x : Fin n) (m : dist (X x) (Y x) ≤ boost F N * r) :
      dist (flow F V Y (pin (g' j).1) x) (flow F V X (pin (g' j).1) x) ≤
        growth F.toDensity * (boost F N * r) :=
    (dist_comm ..).trans_le ((base _ _ _ _ s x).trans (mul_le_mul_of_nonneg_left m p.le))
  refine ⟨b.1,b.2.1,?_⟩
  refine (dist_triangle ..).trans ((add_le_add b.2.2
    ((dist_sub_sub_le ..).trans (add_le_add (l _ h) (l _ e)))).trans_eq ?_)
  unfold pad
  ring

end
end CoulombR12.CutControl
