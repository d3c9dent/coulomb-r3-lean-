import CoulombR12.Angles.Interval

/-! Dimensionless majorant for the large-angle tail. The three terms converge to zero uniformly in the edge and its initial speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

def loss (p : LocalTestParams) (u v w N : ℝ) :=
  u * (Real.log N * N ^ (-(4*p.nu - 10*p.chi))) +
  v * (Real.log N^2 * N ^ (-(2/3+p.nu-7*p.chi))) +
  w * (Real.log N * N ^ (-(9*p.nu/2 - 4*p.chi)))

lemma goes (a : ℕ) (dp : 0 < d) :
    Tendsto (fun N : ℝ => Real.log N ^ a * N ^ (-d)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (a:ℝ) dp).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp [Real.rpow_natCast,Real.rpow_neg hn.le,div_eq_mul_inv]

theorem tends (p : LocalTestParams) (u v w : ℝ) :
    Tendsto (loss p u v w) atTop (𝓝 0) := by
  have h1 : 0 < 4*p.nu - 10*p.chi := by unfold LocalTestParams.chi; linarith [p.hnu_pos]
  have h2 : 0 < 2/3+p.nu-7*p.chi := by unfold LocalTestParams.chi; linarith [p.hnu_pos]
  have h3 : 0 < 9*p.nu/2 - 4*p.chi := by unfold LocalTestParams.chi; linarith [p.hnu_pos]
  unfold loss
  simpa only [pow_one,mul_zero,add_zero] using (((goes 1 h1).const_mul u).add ((goes 2 h2).const_mul v)).add
    ((goes 1 h3).const_mul w)

lemma identity (p : LocalTestParams) (np : 0 < N) (Q u v w : ℝ) :
    (u * (Real.log N * N ^ (-(4*p.nu - 6*p.chi))) +
     v * (Real.log N^2 * N ^ (-(2/3+p.nu-3*p.chi))) +
     w * (Real.log N * N ^ (-(9*p.nu/2)))) * (N*Q^2) =
    loss p u v w N * (N^(1-4*p.chi)*Q^2) := by
  have h (a : ℝ) : N^(-a)*N = N^(-(a-4*p.chi)) * N^(1-4*p.chi) := by
    rw [← Real.rpow_add np]
    nth_rw 2 [← Real.rpow_one N]
    rw [←Real.rpow_add np]
    congr 1
    ring
  have h1 := h (4*p.nu-6*p.chi)
  have h2 := h (2/3+p.nu-3*p.chi)
  have h3 := h (9*p.nu/2)
  rw [show 4*p.nu-6*p.chi-4*p.chi = 4*p.nu-10*p.chi by ring] at h1
  rw [show 2/3+p.nu-3*p.chi-4*p.chi = 2/3+p.nu-7*p.chi by ring] at h2
  unfold loss
  linear_combination (u*Real.log N*Q^2)*h1 + (v*Real.log N^2*Q^2)*h2 + (w*Real.log N*Q^2)*h3

end
end CoulombR12.AngleDetails
