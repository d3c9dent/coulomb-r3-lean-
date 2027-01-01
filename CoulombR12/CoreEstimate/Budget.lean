import CoulombR12.CoreEstimate.Input

/-! Uniform estimate for the error required in the bootstrap inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

variable (d : Input cal f β C₇ s H G)

def mulK (f : Profile P i j) (C₇ : ℝ) :=
  24 * (slope f.c C₇ ^ 3)⁻¹ * pulseTheta P.N f.p f.Q

def discrepancy (f : Profile P i j) (C₇ L G H : ℝ) :=
  2*G + L * (f.C * (1+C₇/f.c)) * (f.p+f.Q*H) * H

include d
lemma Input.coefficient : 0 ≤ mulK f C₇ ∧ mulK f C₇ ≤ coeff cal C₇ := by
  have h := d.cp
  rw [mulK,coeff,d.lower]
  exact ⟨by unfold pulseTheta;positivity [P.hN,f.p_pos,f.hQ],
    mul_le_mul_of_nonneg_left d.deflect (by positivity)⟩

lemma Input.perturbed : 0 ≤ discrepancy f C₇ B.L0 G H ∧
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
  have t := (add_le_add (d.minimum.trans d.radius_le)
    (d.width_price.trans (mul_le_mul_of_nonneg_left d.radius_le
      (by norm_num : (0:ℝ) ≤ 4)))).trans_eq (show G+4*G = 5*G by ring)
  exact (mul_le_of_le_one_right (by positivity [f.p_pos,f.hQ,h.short]) d.width_le).trans
    ((mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (mul_assoc ..).symm)

lemma Input.core_bound :
    (1 + mulK f C₇ * Real.exp (mulK f C₇)) * discrepancy f C₇ B.L0 G H ≤ inner cal C₇*G := by
  obtain ⟨h,p⟩ := d.coefficient
  obtain ⟨e,g⟩ := d.perturbed
  rw [inner,mul_assoc]
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul p (Real.exp_le_exp.mpr p)
    (Real.exp_pos _).le (h.trans p))) g e
      (by positivity [h.trans p])

lemma Input.bootstrap :
    (1 + mulK f C₇ * Real.exp (mulK f C₇)) * discrepancy f C₇ B.L0 G H <
      slope f.c C₇*f.Q/2 := d.core_bound.trans_lt (by rw [d.lower];exact d.smallness)

lemma Input.paid :
    2*(mulK f C₇ * Real.exp (mulK f C₇) * discrepancy f C₇ B.L0 G H) ≤ 2*(inner cal C₇*G) :=
  mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    d.perturbed.1).trans d.core_bound) (by norm_num)

end
end CoulombR12.CoreEstimate
