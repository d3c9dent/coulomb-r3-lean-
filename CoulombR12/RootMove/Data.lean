import CoulombR12.RootMove.Origin

/-! Signed translations recover the relative endpoint phases in either direction along an internal edge. -/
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

structure DataAt (F : FlowData a σ) (a₀ : Route w H) (P : GroupSystem n)
    (V : Fin n → Force σ) (v r : ℝ) (g : Space a₀) : Prop where
  actual : Restore.Actual F.base P
  start : home a₀ g.2 ∈ Icc 0 P.t₁
  origin : g.1 = history P (home a₀ g.2) a₀.origin.val
  valid : ∀ j : ↥(internal a₀), ValidPin σ P (a₀.turn.father j.val).val
    (a₀.turn.child j.val).val v (g.2 j)
  near : ∀ i ∈ a₀.J.verts, Follows F P i.val (V i.val) r
  size : boxScaleP0 n v ≤ r
  pos : 0 ≤ r

def stamp (a₀ : Route w H) (σ : ℝ) (j : ↥(internal a₀)) (p : PinsAt a₀) :=
  clock σ (p j).1

lemma date_meas (a₀ : Route w H) (σ : ℝ) (j : ↥(internal a₀)) :
    Measurable (stamp a₀ σ j) :=
  measurable_const.min ((measurable_pi_apply _).fst.max measurable_const)

lemma date_in (F : FlowData a σ) (j : ↥(internal a₀)) (p : PinsAt a₀) :
    stamp a₀ σ j p ∈ Icc 0 σ :=
  ⟨le_min F.origin.2 (le_max_right ..),min_le_left ..⟩

def relative (j : ↥(internal a₀)) (y : H.verts) (p : PinsAt a₀) :=
  if a₀.turn.child j.val = y then (pre (p j)).2 else -(pre (p j)).2

lemma rel_meas (j : ↥(internal a₀)) (y : H.verts) :
    Measurable (relative j y) := by
  have m : Measurable (fun g : PinsAt a₀ => (pre (g j)).2) := (TreeVolume.pre_cont.measurable.comp (measurable_pi_apply j)).snd
  unfold relative
  by_cases h : a₀.turn.child j.val = y
  · simp only [ite_eq_left h]; exact m
  simp only [ite_eq_right h]; exact m.neg

variable (h : DataAt F a₀ P V v r g)
include h in
lemma at_pin (j : ↥(internal a₀)) :
    stamp a₀ σ j g.2 = pin (g.2 j).1 ∧ stamp a₀ σ j g.2 ∈ Icc 0 P.t₁ := by
  have u := (h.valid j).stamp
  have e : stamp a₀ σ j g.2 = pin (g.2 j).1 := min_eq_right (u.2.trans h.actual.stop)
  exact ⟨e,e.symm ▸ u⟩

include h in
lemma along (j : ↥(internal a₀)) (e : j.val.val = s(x₀,y₀)) :
    let t := stamp a₀ σ j g.2
    dist (relative j y₀ g.2) (history P t y₀.val - history P t x₀.val) ≤ 4*r := by
  have a := (h.valid j).err.trans (mul_le_mul_of_nonneg_left h.size (by norm_num))
  dsimp only
  rw [(at_pin h j).1]
  unfold relative
  rcases Sym2.eq_iff.mp ((a₀.turn.names j.val).symm.trans e) with p|p
  · have ne : a₀.turn.child j.val ≠ y₀ := fun u =>
      (a₀.turn.ne j.val) (congrArg Subtype.val (u.trans p.2.symm))
    rw [ite_eq_right ne,←neg_sub (history P _ x₀.val),dist_neg_neg]
    rwa [p.1,p.2] at a
  rw [ite_eq_left p.1]
  rwa [p.1,p.2] at a

end
end CoulombR12.RootMove
