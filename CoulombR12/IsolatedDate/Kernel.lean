import CoulombR12.ShortPath.Theorem
import CoulombR12.OccupiedCycle.Enlargement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! One-dimensional control of the time difference, uniform in the isolated speed and in the radius floor. -/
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

/-- The Cauchy kernel has the same integral at every positive scale. -/
def kernel (r u s : ℝ) := r/(r^2+(u*s)^2)

lemma kernel_pos (rp : 0 < r) (u s : ℝ) : 0 < kernel r u s := by
  unfold kernel
  positivity

lemma kernel_meas (r u : ℝ) : Measurable (kernel r u) := by
  unfold kernel
  fun_prop

lemma total (rp : 0 < r) (up : 0 < u) :
    (∫⁻ s : ℝ, ENNReal.ofReal (kernel r u s)) = ENNReal.ofReal (Real.pi/u) := by
  have e : kernel r u = fun s => r⁻¹ * (1+(u/r*s)^2)⁻¹ := by
    funext s
    unfold kernel
    field_simp
  have h : Integrable (kernel r u) := by
    rw [e]
    exact (integrable_inv_one_add_mul_sq (div_pos up rp).ne').const_mul _
  rw [←ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall fun s => (kernel_pos rp _ s).le),e,integral_const_mul,
    integral_univ_inv_one_add_mul_sq,abs_of_pos (div_pos up rp)]
  congr 1
  field_simp

lemma inner (rp : 0 < r) (up : 0 < u) (short : |s| * u ≤ r) :
    1/r ≤ 2*kernel r u s := by
  have a : (u*s)^2 ≤ r^2 := by
    rw [←sq_abs,abs_mul,abs_of_pos up,mul_comm]
    exact pow_le_pow_left₀ (by positivity) short _
  unfold kernel
  field_simp
  linarith only [a]

lemma outer (rp : 0 < r) (up : 0 < u) (p : r ≤ L) (l : |s| * u ≤ L) :
    r^2/L^3 ≤ 2*kernel r u s := by
  have lp := rp.trans_le p
  have a : (u*s)^2 ≤ L^2 := by
    rw [←sq_abs,abs_mul,abs_of_pos up,mul_comm]
    exact pow_le_pow_left₀ (by positivity) l _
  unfold kernel
  field_simp
  have v := pow_le_pow_left₀ rp.le p 2
  linarith only [mul_le_mul p (add_le_add v a) (by positivity) lp.le]

end
end CoulombR12.IsolatedDate
