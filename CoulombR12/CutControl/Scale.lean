import CoulombR12.CutControl.Motion

/-! Uniform amplification along an arbitrary number of common internal readings. -/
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

def boost (F : FlowData a σ) : ℕ → ℝ
  | 0 => 2
  | k+1 => growth F.toDensity*(growth F.toDensity * boost F k + 12)

lemma inc (F : FlowData a σ) : Monotone (boost F) := by
  have h := growth_one F.toDensity F.origin.2
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    simp only [boost]
    nlinarith
  | succ i ih =>
    simp only [boost] at ih ⊢
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ih (growth_pos _).le) le_rfl) (growth_pos _).le

lemma big (F : FlowData a σ) (i : ℕ) : 2 ≤ boost F i :=
  inc F (Nat.zero_le _)

lemma next (a : Aligned F a₀ V X r g) (b : Aligned F a₀ V Y r g') (m : j ∈ internal a₀)
    (eq : g j = g' j) (e : label a₀.q j = s(i₀,l₀))
    (u : dist (X i₀) (Y i₀) ≤ boost F i * r) :
    dist (X l₀) (Y l₀) ≤ boost F (i+1) * r := by
  obtain ⟨t,p,h⟩ := same (a j m) (b j m) eq e
  have w := (base F V X Y p i₀).trans (mul_le_mul_of_nonneg_left u (growth_pos _).le)
  have q := (dist_add_add_le ..).trans (add_le_add h w)
  rw [sub_add_cancel,sub_add_cancel] at q
  refine (back F V X Y p _).trans ((mul_le_mul_of_nonneg_left q (growth_pos _).le).trans_eq ?_)
  rw [boost]
  ring

end
end CoulombR12.CutControl
