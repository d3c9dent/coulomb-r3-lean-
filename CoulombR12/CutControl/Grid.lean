import CoulombR12.CutControl.Select

/-! Discretise the endpoint separation before selecting which pin to integrate. -/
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

open PeakTree (Index level)
variable {τ : ℝ}

def scale (n : ℕ) (r τ : ℝ) (i : Index τ) := r * (n:ℝ)^(level τ i)

include rp in
theorem scales (h : Aligned F a₀ 0 X r g) (d₀ : Line a₀ N)
    (nn : 1 < (n:ℝ)) (tp : 0 < τ)
    (rl : (n:ℝ)^(-(1:ℝ)) ≤ r) (ru : r ≤ 1) :
    ∃ b : Index τ, let q := scale n r τ b
      r ≤ q ∧ q ≤ 1 ∧ (1 ≤ q*(n:ℝ)^τ ∨ gap₀ d₀ X ≤ widen F N*(q*(n:ℝ)^τ)) ∧
      ∃ i < d₀.len, Large (g (edge d₀ i)) r q := by
  have np := zero_lt_one.trans nn
  let P (s : ℝ) := r*(n:ℝ)^s ≤ 1 ∧
    (r*(n:ℝ)^s ≤ r ∨ widen F N*(r*(n:ℝ)^s) ≤ gap₀ d₀ X)
  obtain ⟨b,⟨l,y⟩,next⟩ := PeakTree.grid tp P (by simp [P,ru])
  have h₁ : level τ b ≤ 1 := by
    have t := (mul_le_mul_of_nonneg_right rl (Real.rpow_pos_of_pos np (level τ b)).le).trans l
    rw [← Real.rpow_add np] at t
    have k := (Real.rpow_le_rpow_left_iff nn).mp (t.trans_eq (Real.rpow_zero _).symm)
    linarith
  refine ⟨b,le_mul_of_one_le_right rp.le (Real.one_le_rpow nn.le
    (PeakTree.level_nn tp b)),l,?_,select rp h y⟩
  apply or_iff_not_imp_left.mpr
  intro a
  apply le_of_not_gt
  intro c
  apply next (by linarith only [h₁])
  unfold P
  rw [Real.rpow_add np,← mul_assoc]
  exact ⟨(lt_of_not_ge a).le,Or.inr c.le⟩

end
end CoulombR12.CutControl
