import CoulombR12.RetainedForce.Setup

/-! Second-order contribution of the smooth field at the larger width. The same inner coefficient controls the velocity and the integrated error. -/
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

include d
lemma Data.coefficient : 0 ≤ mulK f C₇ ∧ mulK f C₇ ≤ coeff cal C₇ := by
  have h := d.cp
  rw [mulK,CoreEstimate.coeff,d.lower]
  exact ⟨by unfold pulseTheta;positivity [P.hN,f.p_pos,f.hQ],
    mul_le_mul_of_nonneg_left d.deflect (by positivity)⟩

lemma Data.perturbed : 0 ≤ discrepancy f C₇ B.L0 G H ∧
    discrepancy f C₇ B.L0 G H ≤ perturb cal C₇*G := by
  have h := d.toCenter
  have a := B.hL0
  have p := zero_lt_one.trans_le h.one
  have l := cal.cp
  have u := cal.Cp
  have g := d.gp
  rw [discrepancy,d.lower,d.upper,perturb,add_mul _ _ G]
  constructor
  · positivity [f.p_pos,f.hQ,h.short]
  refine add_le_add le_rfl ?_
  have t : (f.p+f.Q*H)*H ≤ 5*G := by
    rw [add_mul,mul_assoc,←sq]
    have i := (mul_le_of_le_one_right f.p_pos.le d.width_le).trans (d.minimum.trans d.radius_le)
    linarith only [i,d.second_order.trans d.radius_le,g]
  rw [mul_assoc _ (f.p+f.Q*H)]
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (mul_assoc ..).symm

lemma Data.core_bound :
    (1 + mulK f C₇ * Real.exp (mulK f C₇)) * discrepancy f C₇ B.L0 G H ≤ inner cal C₇*G := by
  obtain ⟨h,p⟩ := d.coefficient
  obtain ⟨e,g⟩ := d.perturbed
  rw [CoreEstimate.inner,mul_assoc]
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul p (Real.exp_le_exp.mpr p)
    (Real.exp_pos _).le (h.trans p))) g e
      (by positivity [h.trans p])

lemma Data.bootstrap :
    (1 + mulK f C₇ * Real.exp (mulK f C₇)) * discrepancy f C₇ B.L0 G H <
      slope f.c C₇*f.Q/2 := d.core_bound.trans_lt (by rw [d.lower];exact d.smallness)

lemma Data.paid :
    2*(mulK f C₇ * Real.exp (mulK f C₇) * discrepancy f C₇ B.L0 G H) ≤ 2*(inner cal C₇*G) :=
  mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    d.perturbed.1).trans d.core_bound) (by norm_num)

end
end CoulombR12.RetainedForce
