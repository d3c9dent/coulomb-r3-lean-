import CoulombR12.RetainedForce.Perturbation

/-! Velocity and force errors across exactly the part of the core available before stopping, even when the observation ends at the pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B}
attribute [local irreducible] Density.move Returns.Force.go
variable (d : Data cal f C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : OrbitAt B e s K)

def available (t s H : ℝ) := Icc 0 t ∩ Icc (s-H) (s+H)

lemma pin_mem (j : s ∈ Icc 0 t) (h : 0 ≤ H) : s ∈ available t s H :=
  ⟨j,sub_le_self _ h,le_add_of_nonneg_right h⟩

lemma displacement (j : t ∈ available T s H) : |t-s| ≤ H :=
  abs_le.mpr ⟨by linarith [j.2.1],by linarith [j.2.2]⟩

include d l m in
theorem core :
    (∀ u ∈ available P.t₁ s H, ‖(P.x e.left u-P.x e.right u)-K.z u‖ <
      P.r e.left e.right u/2) ∧
    (∀ u ∈ available P.t₁ s H, ‖P.vRel e.left e.right u - K.v u‖ ≤ inner cal C₇ * G) ∧
    (∫ u in available P.t₁ s H, ‖impulseError P e.left e.right K u‖) ≤
      2*(inner cal C₇*G) := by
  let x := max 0 (s-H)
  let y := min P.t₁ (s+H)
  have eq : available P.t₁ s H = Icc x y := Icc_inter_Icc
  have c := pin_mem d.date d.short.le
  rw [eq] at c ⊢
  have low : 0 ≤ x := le_max_left ..
  have high : y ≤ P.t₁ := min_le_left ..
  have l₁ : s-x ≤ H := by linarith only [show s-H ≤ x from le_max_right ..]
  have l₂ : y-s ≤ H := by linarith only [show y ≤ s+H from min_le_right ..]
  have t := high.trans d.actual.stop
  have len : y-x ≤ 1 := by linarith only [low,t.trans B.hT_le_one]
  have pred := f.hardpredict_core_of_pin Y K l.stop l.count (m.count.trans l.count.symm)
    (fun x _ => l.radius x) c.1 c.2 low (high.trans_eq l.stop.symm)
    (t.trans_eq m.total.symm) len d.short.le (d.small.trans (half_le_self f.law.lp.le))
    l₁ l₂ d.gp.le l.ext d.central ((l.pos s).trans m.anchor.symm)
    ((l.vel s).trans m.speed.symm)
  dsimp only at pred
  rw [l.slope] at pred
  obtain ⟨z,v,r⟩ := pred d.bootstrap
  refine ⟨fun u h => ?_,fun u h => ?_,?_⟩
  · have i := z u h
    rwa [l.radius,l.pos] at i
  · rw [←l.vel];exact (v u h).trans d.core_bound
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (c.1.trans c.2)]
  simp only [impulseError]
  simp_rw [l.pos,l.count] at r
  exact r.trans d.paid

end
end CoulombR12.RetainedForce
