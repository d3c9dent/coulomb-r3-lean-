import CoulombR12.Fan.Scales
import CoulombR12.Fan.Remote
import CoulombR12.Fan.Close
import CoulombR12.Initial.Net

/-! A common polynomial budget for ordinary steps and for the extra gain from the first two steps. Exponents are expressed in the normalized particle count. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

def cut (N : ℝ) := N^(-ud)
def short (N : ℝ) := N^(-(0.36:ℝ))
def medium (N : ℝ) := N^(-(0.18:ℝ))
def allowance (N : ℝ) := N^(-(0.01:ℝ))
def radius (N : ℝ) := N^(-1/2+2*ud)
def largeCost (N : ℝ) := N^(-1+η)
def smallCost (N : ℝ) := N^(-1-ud)
def scope (N R : ℝ) := 3*swept R*short N

lemma small_pos (p : 0 < N) : 0 < smallCost N := Real.rpow_pos_of_pos p _
lemma large_pos (p : 0 < N) : 0 < largeCost N := Real.rpow_pos_of_pos p _
lemma radius_pos (p : 0 < N) : 0 < radius N := Real.rpow_pos_of_pos p _
lemma short_pos (p : 0 < N) : 0 < short N := Real.rpow_pos_of_pos p _
lemma medium_pos (p : 0 < N) : 0 < medium N := Real.rpow_pos_of_pos p _
lemma allowance_pos (p : 0 < N) : 0 < allowance N := Real.rpow_pos_of_pos p _
lemma cut_pos (p : 0 < N) : 0 < cut N := Real.rpow_pos_of_pos p _
lemma cut_le (p : 1 ≤ N) : cut N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p (neg_nonpos.mpr ud_pos.le)
lemma square_root (p : 1 ≤ N) : Real.sqrt (scale N) ≤ cut N ^ 2 := by
  have j := zero_lt_one.trans_le p
  rw [Real.sqrt_eq_rpow,scale,cut,←Real.rpow_mul j.le,←Real.rpow_mul_natCast j.le]
  exact Real.rpow_le_rpow_of_exponent_le p (by norm_num [γ₀,ud])
lemma short_medium (p : 1 ≤ N) : short N ≤ medium N :=
  Real.rpow_le_rpow_of_exponent_le p (by norm_num)
lemma radius_small (p : 1 ≤ N) : radius N ≤ allowance N :=
  Real.rpow_le_rpow_of_exponent_le p (by norm_num [ud])

lemma absorb (C : ℝ) (i : a < b) : ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^a ≤ (n:ℝ)^b := by
  filter_upwards [Subpower.const C (b-a) (by linarith),eventually_gt_atTop 0] with n t hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  simpa only [←Real.rpow_add np,sub_add_cancel] using
    mul_le_mul_of_nonneg_right t (Real.rpow_pos_of_pos np a).le

lemma shrink (dp : 0 < d) (h : a < 0) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^a ≤ d := by
  filter_upwards [absorb (1/d) h] with n t
  rwa [Real.rpow_zero,one_div,inv_mul_le_iff₀ dp,mul_one] at t

structure Prices (B : IntervalBackground) (R : ℝ) (n : ℕ) : Prop where
  base : 1 ≤ (n:ℝ)
  fit : 5*scale n ≤ radius n*cut n
  room : radius n ≤ short n/4
  ticket : smallCost n ≤ largeCost n/2
  plain : unitCost B R * scale n ^ 2 * (Real.sqrt (scale n)+1^2) ≤ largeCost n/2
  slow : unitCost B R * scale n ^ 2 * (Real.sqrt (scale n)+cut n^2) ≤ smallCost n
  near : nearCoeff B R * radius n^2 * (allowance n+radius n) ≤ smallCost n
  mid₀ : midCoeff B R * radius n^4 * (short n^3)⁻¹ * medium n ≤ smallCost n
  mid₁ : midCoeff B R * radius n^4 * (medium n^3)⁻¹ ≤ smallCost n
  far : remoteCoeff B R * radius n^2 * LaunchTest.tolerance n ≤ smallCost n
  thin : cubic B * scope n R ^ 3 ≤ allowance n * smallCost n

end
end CoulombR12.Fan
