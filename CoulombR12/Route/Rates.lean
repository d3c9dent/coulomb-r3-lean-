import CoulombR12.Tree.Field

/-! A single radius suffices for the two short estimates with two ordinary edges. Both absorb the pair of logarithmic density bounds before the fifth root. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {C A D M R T s t p q N η : ℝ}

def h₀ : ℝ := 10^(-5:ℤ)
def coarse (N : ℝ) := N^(-(h₀/4))
def wide (N : ℝ) := N^(-(0.000002:ℝ))
def gain (N : ℝ) := N^(-Initial.ud)
def major (A q N : ℝ) := ENNReal.ofReal (A*Real.log N^q)

theorem slack : Initial.ud < (0.000002:ℝ)*0.01 := by norm_num [Initial.ud]

lemma gain_pos (n : 0 < N) : 0 < gain N := Real.rpow_pos_of_pos n _

theorem absorb (C q : ℝ) (cn : 0 ≤ C) (b : s < t) :
    ∀ᶠ N : ℝ in atTop, C * Real.log N^q * N^s ≤ N^t := by
  have j := (isLittleO_log_rpow_rpow_atTop (s:=t-s) q (by linarith)).const_mul_left C
  filter_upwards [j.bound (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop (1:ℝ)] with N h n
  have pn := zero_lt_one.trans_le n
  have u := Real.log_nonneg n
  norm_num [Real.norm_of_nonneg (Real.rpow_nonneg pn.le _),
    Real.norm_of_nonneg (mul_nonneg cn (Real.rpow_nonneg u _))] at h
  simpa only [←Real.rpow_add pn,sub_add_cancel] using
    mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos pn s).le

lemma constants (C : ℝ) (cn : 0 ≤ C) (b : s < t) :
    ∀ᶠ N : ℝ in atTop, C*N^s ≤ N^t := by
  simpa using absorb C 0 cn b

theorem radius (C : ℝ) (cn : 0 ≤ C) (tp : 0 < T) :
    ∀ᶠ N : ℝ in atTop, 0 < wide N ∧ wide N ≤ 1 ∧ wide N ≤ T ∧
      C*coarse N ≤ wide N ∧ C*roughDelta N^(150:ℝ) ≤ wide N := by
  filter_upwards [constants C cn (show -(h₀/4) < -(0.000002:ℝ) by norm_num [h₀]),
    constants C cn (show -(1/20:ℝ) < -(0.000002:ℝ) by norm_num),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.000002)).eventually (gt_mem_nhds tp),
    eventually_ge_atTop (1:ℝ)] with N b d g n
  have np := zero_lt_one.trans_le n
  rw [Tree.radius_eq np]
  exact ⟨Real.rpow_pos_of_pos np _,Real.rpow_le_one_of_one_le_of_nonpos n
    (by norm_num),le_of_lt g,b,d⟩

theorem weaker (n : 1 ≤ N) : gain N ≤ N^(-Tree.reserve) :=
  Real.rpow_le_rpow_of_exponent_le n (neg_le_neg Tree.reserve_short)


end
end CoulombR12.Route
