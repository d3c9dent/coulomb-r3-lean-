import CoulombR12.KeplerDetails.Motion

/-! Two-sided virial estimate without a choice of time direction. The pin contribution is subtracted before the scale comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {K : KeplerSolution} {N C Q H T a b t u p c m L : ℝ}
set_option synthInstance.maxSize 8192

theorem product (ha : a ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    K.energy a * |t-a| - |inner ℝ (K.z a) (K.v a)| ≤ |inner ℝ (K.z t) (K.v t)| ∧
    |inner ℝ (K.z t) (K.v t)| ≤ ‖K.z t‖ * ‖K.v t‖ := by
  refine ⟨?_,abs_real_inner_le_norm _ _⟩
  rcases le_total a t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),mul_comm (K.energy a)]
    linarith [K.virial_ge_energy h ha ha ht,
      le_abs_self (inner ℝ (K.z t) (K.v t)),neg_le_abs (inner ℝ (K.z a) (K.v a))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,mul_comm (K.energy a)]
    linarith [K.virial_ge_energy h ha ht ha,
      neg_le_abs (inner ℝ (K.z t) (K.v t)),le_abs_self (inner ℝ (K.z a) (K.v a))]

theorem growth (ha : a ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T)
    (cp : 0 < c) (start : |inner ℝ (K.z a) (K.v a)| ≤ c/2 * H * Q^2)
    (low : c * Q^2 ≤ K.energy a) (later : H ≤ |t-a|) :
    c/2 * |t-a| * Q^2 ≤ |inner ℝ (K.z t) (K.v t)| := by
  have g := mul_le_mul_of_nonneg_right low (abs_nonneg (t-a))
  have v := mul_le_mul_of_nonneg_right later (show 0 ≤ c/2 * Q^2 by positivity)
  exact le_trans (by linarith only [g,v,start]) (product ha ht).1

end
end CoulombR12.KeplerDetails
