import CoulombR12.RootMove.Data

/-! A deterministic phase chart at launch, followed by one evolution, translation and return to launch per edge. -/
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

def step (F : FlowData a σ) : ℕ → ℝ
  | 0 => 1
  | l+1 => growth F.toDensity * (growth F.toDensity*step F l+5)+1

lemma large (F : FlowData a σ) (l : ℕ) : 1 ≤ step F l := by
  have a := growth_pos F.toDensity
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [step]
    have : 0 ≤ step F l := zero_le_one.trans ih
    exact le_add_of_nonneg_left (by positivity)

lemma step_inc (F : FlowData a σ) : Monotone (step F) := by
  apply monotone_nat_of_le_succ
  intro l
  have a := growth_one F.toDensity F.origin.2
  have b := zero_le_one.trans (large F l)
  have u := le_mul_of_one_le_left b a
  have c := le_mul_of_one_le_left (show 0 ≤ growth F.toDensity*step F l+5 by linarith) a
  rw [step]
  linarith

def controls (F : FlowData a σ) (V : Fin n → Force σ) (a₀ : Route w H) (v : ℝ)
    (x : H.verts) (l : ℕ) (f : Chart a₀) :=
  ∀ {P : GroupSystem n} {g : Space a₀} {r : ℝ}, DataAt F a₀ P V v r g →
    dist (f.run g) (history P 0 x.val) ≤ step F l*r

def startAt (F : FlowData a σ) (V : Fin n → Force σ) (a₀ : Route w H) :=
  advance (root a₀) F (V a₀.origin.val) (fun p => clock σ (home a₀ p)) (fun _ => 0)
    (measurable_const.min ((home_meas a₀).max measurable_const)) measurable_const
    (fun _ => ⟨le_min F.origin.2 (le_max_right ..),min_le_left ..⟩) (fun _ => F.origin)

lemma initial (F : FlowData a σ) (V : Fin n → Force σ) (a₀ : Route w H) (v : ℝ) :
    controls F V a₀ v a₀.origin 0 (startAt F V a₀) := by
  intro P g r h
  have u := h.start
  have eq : clock σ (home a₀ g.2) = home a₀ g.2 :=
    (congrArg (min σ) (max_eq_left u.1)).trans (min_eq_right (u.2.trans h.actual.stop))
  change dist ((V a₀.origin.val).go F.toDensity (clock σ (home a₀ g.2)) 0 g.1) _ ≤ _
  rw [eq,h.origin,dist_comm,step,one_mul]
  exact h.near _ a₀.stay _ u _ (left_mem_Icc.mpr (u.1.trans u.2))

def hop (F : FlowData a σ) (V : Fin n → Force σ) (f : Chart a₀)
    (x y : H.verts) (j : ↥(internal a₀)) :=
  let u := advance f F (V x.val) (fun _ => 0) (stamp a₀ σ j) measurable_const
    (date_meas ..) (fun _ => F.origin) (date_in F j)
  advance (shift u (relative j y) (rel_meas j y)) F (V y.val) (stamp a₀ σ j)
    (fun _ => 0) (date_meas ..) measurable_const (date_in F j) (fun _ => F.origin)

end
end CoulombR12.RootMove
