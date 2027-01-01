import CoulombR12.RootMove.Hop

/-! A root chart at the actual retained date with simultaneous bounds on both endpoint phases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RootMove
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

variable {g : Space a₀} {t s : ℝ}
    (start : x₀ ∈ a₀.J.verts)
    (stop : y₀ ∈ a₀.J.verts)
    (mj : j ∈ internal a₀)
    (e₁ : j.val = s(x₀,y₀))
variable (h : DataAt F a₀ P V v r g)
    {f : Chart a₀} {l N : ℕ}
    (size : (graphOf a₀).edgeSet.ncard ≤ N)

def landing (F : FlowData a σ) (V : Fin n → Force σ)
    (j : ↥(internal a₀)) (f : Chart a₀) :=
  advance f F (V (a₀.turn.father j.val).val) (fun _ => 0) (stamp a₀ σ j)
    measurable_const (date_meas ..) (fun _ => F.origin) (date_in F j)

def factor (F : FlowData a σ) (N : ℕ) :=
  growth F.toDensity * step F (N+1)+5

lemma big (F : FlowData a σ) (N : ℕ) : 1 ≤ factor F N := by
  have a := mul_pos (growth_pos F.toDensity)
    (zero_lt_one.trans_le (large F (N+1)))
  unfold factor; linarith

def Target (a₀ : Route w H) (j : ↥(internal a₀)) (P : GroupSystem n)
    (u : PhasePoint) (p : RoughPin) (r : ℝ) :=
  dist u (history P (pin p.1) (a₀.turn.father j.val).val) ≤ r ∧
  dist (u+(pre p).2) (history P (pin p.1) (a₀.turn.child j.val).val) ≤ r

include h in
lemma arrives (j : ↥(internal a₀))
    (c : controls F V a₀ v (a₀.turn.father j.val) (N+1) f) :
    Target a₀ j P ((landing F V j f).run g) (g.2 j) (factor F N*r) := by
  have y := (Interior.ends a₀.turn j.property).2
  have p := (h.valid j).stamp
  have u := DoubleVisit.propagated h.actual (h.near _ y) p (c h)
  let x := history P (pin (g.2 j).1) (a₀.turn.father j.val).val
  let b := history P (pin (g.2 j).1) (a₀.turn.child j.val).val
  let t := (landing F V j f).run g
  have z : dist t x ≤ growth F.toDensity*(step F (N+1)*r)+r := by
    unfold t landing advance
    simp only [(at_pin h j).1]
    exact u
  have l := dist_add_add_le t (pre (g.2 j)).2 x (b-x)
  rw [add_sub_cancel] at l
  unfold factor
  exact ⟨z.trans (by linarith only [h.pos]),
    l.trans ((add_le_add z (h.valid j).err).trans (by linarith only [h.size]))⟩

include size in
lemma find (F : FlowData a σ) (V : Fin n → Force σ) (j : ↥(internal a₀)) (v : ℝ) :
    ∃ f : Chart a₀, ∀ {P : GroupSystem n} {g : Space a₀} {r : ℝ},
      DataAt F a₀ P V v r g → Target a₀ j P (f.run g) (g.2 j) (factor F N*r) := by
  obtain ⟨f,c⟩ := reach (Interior.ends a₀.turn j.property).2 size F V v
  exact ⟨landing F V j f,fun {_ _ _} h => arrives h j c⟩

end
end CoulombR12.RootMove
