import CoulombR12.IsolatedDate.Kernel

/-! The choice between total mass and two-date volume with an explicit integrable majorant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

def extra (Q A b : ℝ) := A^3/(Q*b^2)

def shape (Q A b u s : ℝ) := kernel Q u s + extra Q A b * kernel b u s

lemma extra_nn (qp : 0 < Q) (an : 0 ≤ A) (bp : 0 < b) : 0 ≤ extra Q A b := by
  unfold extra
  positivity

lemma shape_pos (qp : 0 < Q) (an : 0 ≤ A) (bp : 0 < b) (u s : ℝ) :
    0 < shape Q A b u s :=
  add_pos_of_pos_of_nonneg (kernel_pos qp ..)
    (mul_nonneg (extra_nn qp an bp) (kernel_pos bp ..).le)

lemma shape_m (Q A b u : ℝ) : Measurable (shape Q A b u) :=
  (kernel_meas ..).add ((kernel_meas ..).const_mul _)

lemma cube (l : 0 ≤ L) (a : 0 ≤ A) : (L+A)^3 ≤ 4*(L^3+A^3) := by
  linarith only [mul_nonneg (add_nonneg l a) (sq_nonneg (L-A))]

lemma choice (qp : 0 < Q) (an : 0 ≤ A) (bp : 0 < b) (up : 0 < u)
    (bl : b ≤ L) (k : |s| *u ≤ L) :
    Q^2/L^3 ≤ 8*shape Q A b u s ∨ (L+A)^3/(Q*L^3) ≤ 8*shape Q A b u s := by
  have kp := kernel_pos qp u s
  have e := extra_nn qp an bp
  have lp := bp.trans_le bl
  unfold shape
  rcases le_total Q L with p|p
  · left
    linarith only [outer qp up p k,kp,mul_nonneg e (kernel_pos bp u s).le]
  right
  have f := inner qp up (k.trans p)
  have g := mul_le_mul_of_nonneg_left (outer bp up bl k) e
  calc
    _ ≤ 4*(L^3+A^3)/(Q*L^3) :=
      div_le_div_of_nonneg_right (cube lp.le an) (by positivity)
    _ = 4*(1/Q+extra Q A b*(b^2/L^3)) := by unfold extra;field_simp
    _ ≤ _ := by linarith only [f,g]

lemma shape_integral (qp : 0 < Q) (an : 0 ≤ A) (bp : 0 < b) (up : 0 < u) :
    (∫⁻ s : ℝ, ENNReal.ofReal (shape Q A b u s)) =
      ENNReal.ofReal (Real.pi/u*(1+extra Q A b)) := by
  have lp := extra_nn qp an bp
  simp_rw [shape, ENNReal.ofReal_add (kernel_pos qp _ _).le
    (mul_nonneg lp (kernel_pos bp _ _).le),ENNReal.ofReal_mul lp]
  rw [lintegral_add_left (kernel_meas Q u).ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,total bp up,total qp up,
    ←ENNReal.ofReal_mul lp,←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end CoulombR12.IsolatedDate
