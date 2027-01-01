import CoulombR12.CutPath.Exist

/-! A measurable phase constraint satisfied at every pin of a comparison model. -/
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

def reading (F : FlowData a σ) (a₀ : Route w H) (V : Fin n → Force σ)
    (X : Fin n → PhasePoint) (j : Ed a₀.q) (r : ℝ) (u : RoughPin) :=
  Close F.toDensity (V (tip a₀ j)) (V (foot a₀ j)) (X (tip a₀ j)) (X (foot a₀ j)) (6*r) u

def Aligned (F : FlowData a σ) (a₀ : Route w H) (V : Fin n → Force σ)
    (X : Fin n → PhasePoint) (r : ℝ) (g : Ed a₀.q → RoughPin) :=
  ∀ j ∈ internal a₀, reading F a₀ V X j r (g j)

lemma near_model (a : DataAt F a₀ P V v r b)
    (h : i₀ ∈ (graphOf a₀).verts) (u : t ∈ Icc 0 P.t₁) :
    dist (history P t i₀) ((V i₀).go F.toDensity 0 t (history P 0 i₀)) ≤ r := by
  obtain ⟨i,m,rfl⟩ := h
  exact a.near i m _ (left_mem_Icc.mpr (u.1.trans u.2)) _ u

lemma exact_read (a : DataAt F a₀ P V v r b)
    (m : j ∈ internal a₀) (u : b.2 ⟨j,m⟩ = g j) :
    reading F a₀ V (history P 0) j r (g j) := by
  have e := a.valid ⟨j,m⟩
  rw [u] at e
  have x := Interior.ends a₀.turn m
  have l := near_model a (RepeatPins.vertex x.1) e.stamp
  have f := near_model a (RepeatPins.vertex x.2) e.stamp
  refine ⟨e.low,(le_abs_self _).trans e.abs,?_⟩
  exact (dist_triangle ..).trans ((add_le_add e.err
    ((dist_sub_sub_le ..).trans (add_le_add l f))).trans (by linarith only [a.size]))

lemma aligned (a : DataAt F a₀ P V v r b)
    (u : ∀ j, ∀ m : j ∈ internal a₀, b.2 ⟨j,m⟩ = g j) :
    Aligned F a₀ V (history P 0) r g :=
  fun _ m => exact_read a m (u _ m)

end
end CoulombR12.CutControl
