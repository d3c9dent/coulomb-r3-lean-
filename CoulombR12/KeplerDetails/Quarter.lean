import CoulombR12.KeplerDetails.Scales

/-! Integrate the physical velocity difference on either side of the pin. Make the relative position error at most one quarter of the physical radius. -/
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

theorem distance (P : IsolatedPair) (ha : a ∈ Icc 0 P.s) (ht : t ∈ Icc 0 P.s)
    (ka : a ∈ Icc 0 K.T) (kt : t ∈ Icc 0 K.T) (eq : P.y a = K.z a)
    (good : ∀ s ∈ uIcc a t, ‖P.v s - K.v s‖ ≤ L) :
    ‖P.y t - K.z t‖ ≤ |∫ s in a..t, ‖P.v s - K.v s‖| ∧
    |∫ s in a..t, ‖P.v s - K.v s‖| ≤ L * |t-a| := by
  have i := (P.hv_cont.mono (uIcc_subset_Icc ha ht)).intervalIntegrable (μ:=volume)
  have j := (K.hv_cont.mono (uIcc_subset_Icc ka kt)).intervalIntegrable (μ:=volume)
  have h : P.y t - K.z t = ∫ s in a..t, P.v s - K.v s := by
    rw [intervalIntegral.integral_sub i j,←P.hy_int a ha t ht,←K.hz_int a ka t kt,eq]
    abel
  rw [h]
  refine ⟨intervalIntegral.norm_integral_le_abs_integral_norm,?_⟩
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun s hs => by rw [norm_norm]; exact good s (uIoc_subset_uIcc hs)

theorem quarter (cp : 0 < c) (cn : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ (P : IsolatedPair) (K : KeplerSolution) (a t Q : ℝ),
      0 < Q → Q⁻¹ ≤ N^(1/6:ℝ) →
      a ∈ Icc 0 P.s → t ∈ Icc 0 P.s → a ∈ Icc 0 K.T → t ∈ Icc 0 K.T → P.y a = K.z a →
      (∀ s ∈ uIcc a t, ‖P.v s - K.v s‖ ≤ C * error N) → c * Q * |t-a| ≤ P.r t →
      ‖P.y t - K.z t‖ ≤ P.r t / 4 := by
  have m := ((tendsto_rpow_neg_atTop (show 0 < (2/15:ℝ) by norm_num)).const_mul C).eventually
    (gt_mem_nhds (show C*0 < c/4 by rw [mul_zero];positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),m] with n np small P K a t Q qp qi ha ht ka kt eq good r
  have s : C*n^(-(2/15:ℝ)) < c/4 := small
  have g : error n / Q ≤ n^(-(2/15:ℝ)) := by
    rw [div_eq_mul_inv,error]
    refine (mul_le_mul_of_nonneg_left qi (by positivity : 0 ≤ n^(-(3/10:ℝ)))).trans_eq ?_
    rw [←Real.rpow_add np]; norm_num
  have b := (mul_le_mul_of_nonneg_left g cn).trans s.le
  rw [←mul_div_assoc,div_le_iff₀ qp] at b
  have d := distance P ha ht ka kt eq good
  exact d.1.trans (d.2.trans ((mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans
    (by linarith only [r])))

end
end CoulombR12.KeplerDetails
