import CoulombR12.Mixed.Ready

/-! Weak and recent impulse bounds before unifying the exponents. A fixed A₀ is absorbed only in the asymptotic comparison. -/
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

variable (p₀ : LocalTestParams)

lemma weak (np : 0 < N) (dp : 0 ≤ D) (weak : D ≤ N^(-p₀.a/2)) :
    (D/N)^(1/3:ℝ) ≤ N^(-(1/3:ℝ)-p₀.a/6) := by
  refine (Real.rpow_le_rpow (div_nonneg dp np.le)
    (div_le_div_of_nonneg_right weak np.le) (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg np.le _) np.le,←Real.rpow_mul np.le,
    ←Real.rpow_sub np]
  congr 1
  ring

lemma recent (hn : 1 ≤ N) (ap : 0 ≤ A) (hw : x ≤ N^(4*p₀.sigma)) :
    Real.sqrt (A*Real.log N*x/N) ≤
      Real.sqrt (A*Real.log N)*N^(-(1/2:ℝ)+2*p₀.sigma) := by
  have np := zero_lt_one.trans_le hn
  have l := mul_nonneg ap (Real.log_nonneg hn)
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw l) np.le)).trans_eq ?_
  rw [mul_div_assoc,Real.sqrt_mul l]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.div_rpow (Real.rpow_nonneg np.le _) np.le,
    ←Real.rpow_mul np.le,←Real.rpow_sub np]
  congr 1
  ring

theorem recent_power (ap : 0 < A) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, w ≤ n^(4*p₀.sigma) →
      Real.sqrt (A*Real.log n*w/n) ≤ n^(-(1/3:ℝ)-p₀.a/6) := by
  have l := p₀.sigma_le_ten_neg10
  norm_num at l
  have v : 0 < 1/3 - p₀.a/3 - 4*p₀.sigma := by
    unfold LocalTestParams.a LocalTestParams.rho
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_log_lt_power v ap] with N hn e w hw
  have np := zero_lt_one.trans hn
  rw [Real.sqrt_le_iff]
  refine ⟨Real.rpow_nonneg np.le _,?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (mul_nonneg ap.le (Real.log_nonneg hn.le))) np.le).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e.le
    (Real.rpow_nonneg np.le _)) np.le).trans_eq ?_
  rw [←Real.rpow_add np,←Real.rpow_natCast,←Real.rpow_mul np.le]
  nth_rw 2 [←Real.rpow_one N]
  rw [←Real.rpow_sub np]
  congr 1
  push_cast
  ring

end
end CoulombR12.MixedDetails
