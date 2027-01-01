import CoulombR12.CutControl.Anchor

/-! Compare two initial states at matched pins in either direction. -/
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

def flow (F : FlowData a σ) (V : Fin n → Force σ) (X : Fin n → PhasePoint) (t : ℝ)
    (i : Fin n) := (V i).go F.toDensity 0 t (X i)

lemma base (F : FlowData a σ) (V : Fin n → Force σ)
    (X Y : Fin n → PhasePoint) (h : t ∈ Icc 0 σ) (i : Fin n) :
    dist (flow F V X t i) (flow F V Y t i) ≤ growth F.toDensity * dist (X i) (Y i) :=
  (V i).dist_go _ F.origin h _ _

lemma back (F : FlowData a σ) (V : Fin n → Force σ)
    (X Y : Fin n → PhasePoint) (h : t ∈ Icc 0 σ) (i : Fin n) :
    dist (X i) (Y i) ≤ growth F.toDensity * dist (flow F V X t i) (flow F V Y t i) := by
  have a := (V i).dist_go F.toDensity h F.origin (flow F V X t i) (flow F V Y t i)
  unfold flow at a
  rw [Force.go_comp _ _ F.origin h F.origin,Force.go_comp _ _ F.origin h F.origin,
    Force.go_self _ _ F.origin,Force.go_self _ _ F.origin] at a
  exact a

lemma same (a : reading F a₀ V X j r (g j)) (b : reading F a₀ V Y j r (g' j))
    (eq : g j = g' j) (e : label a₀.q j = s(i₀,l₀)) :
    ∃ t ∈ Icc 0 σ, dist (flow F V X t l₀-flow F V X t i₀)
      (flow F V Y t l₀-flow F V Y t i₀) ≤ 12*r := by
  rw [←eq] at b
  let t := pin (g j).1
  refine ⟨t,⟨le_max_right ..,max_le a.2.1 F.origin.2⟩,?_⟩
  have h := (dist_triangle_left _ _ _).trans (add_le_add a.2.2 b.2.2)
  rw [RepeatPins.names] at e
  rcases Sym2.eq_iff.mp e with x|x
  · rw [←x.1,←x.2,←neg_sub (flow F V X t _),←neg_sub (flow F V Y t _),dist_neg_neg]
    exact h.trans (by linarith)
  rw [←x.1,←x.2]
  exact h.trans (by linarith)

end
end CoulombR12.CutControl
