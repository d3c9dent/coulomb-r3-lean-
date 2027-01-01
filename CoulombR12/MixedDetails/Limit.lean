import CoulombR12.AngleDetails.Powers
import CoulombR12.Mixed.Ready

/-! The full logarithmic price is little-o of the required threshold, with the manuscript's one-third and two-thirds exponents. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

lemma dominated (C : ℝ) (xy : x < y) (h : 0 < z) :
    ∀ᶠ n : ℝ in atTop, C * Real.log n * n^x < z * n^y := by
  have d := ((AngleDetails.goes 1 (sub_pos.mpr xy)).const_mul C).eventually
    (gt_mem_nhds (show C * 0 < z by rwa [mul_zero]))
  filter_upwards [d,eventually_gt_atTop (0:ℝ)] with n hd np
  change C*(Real.log n ^ 1 * n^(-(y-x))) < z at hd
  rw [pow_one,neg_sub,Real.rpow_sub np,←mul_div_assoc,←mul_div_assoc,←mul_assoc] at hd
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos np _)).mp hd

theorem recent_small (p : LocalTestParams) (K A : ℝ) (h : 0 < z) :
    ∀ᶠ n : ℝ in atTop,
      2*K*(A*Real.log n)*n^(-(3/100:ℝ)+4*p.sigma) +
      4*K*(A*Real.log n)*n^(-(1/3000:ℝ)+8*p.sigma/3) < z*n^(-p.chi/5) := by
  have a := p.sigma_le_ten_neg10
  have b := p.chi_le_ten_neg4
  norm_num at a b
  have l : -(3/100:ℝ)+4*p.sigma < -p.chi/5 := by linarith
  have r : -(1/3000:ℝ)+8*p.sigma/3 < -p.chi/5 := by linarith
  filter_upwards [dominated (2*K*A) l (half_pos h),dominated (4*K*A) r (half_pos h)]
    with n hl hr
  linarith only [hl,hr]

theorem small_light (C : ℝ) (g : -v/60 + 2*max a (2*b)/3 < -d) (h : 0 < z) :
    ∀ᶠ n : ℝ in atTop, C*Real.log n*n^(-v/20/3+2*max a (2*b)/3) < z*n^(-d) :=
  dominated C (by linarith) h

end
end CoulombR12.MixedDetails
