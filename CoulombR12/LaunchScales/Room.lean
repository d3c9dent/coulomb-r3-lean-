import CoulombR3.Section1.FirstMomentAC

/-! All fixed logarithmic factors in the target radius comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LaunchScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Asymptotics

/-- Uniform form of (exception:room). The lower cutoff is imposed on p
only after the common N threshold, and C may be any real logarithmic exponent. -/
theorem room (C ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, N ^ (-(0.499:ℝ)) ≤ p →
      N ^ (-(1/4:ℝ)) * (1 + Real.log N) ^ C ≤ ε * p^(0.45:ℝ) := by
  let δ : ℝ := 1/50
  have dp : 0 < δ := by norm_num [δ]
  let a := Real.exp 1
  have ap : 0 < a := Real.exp_pos 1
  have top : Tendsto (fun N : ℝ => a * N) atTop atTop := tendsto_id.const_mul_atTop ap
  have q := (isLittleO_log_rpow_rpow_atTop C dp).bound (div_pos ep (Real.rpow_pos_of_pos ap δ))
  filter_upwards [top.eventually q,eventually_ge_atTop (1:ℝ)] with N h n p r
  have np := zero_lt_one.trans_le n
  have k := Real.log_nonneg n
  have l : Real.log (a*N) = 1 + Real.log N := by rw [Real.log_mul ap.ne' np.ne',Real.log_exp]
  have t : (1 + Real.log N)^C ≤ ε*N^δ := by
    change ‖Real.log (a*N)^C‖ ≤ ε/a^δ * ‖(a*N)^δ‖ at h
    rw [l,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      Real.mul_rpow ap.le np.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h
    exact h
  calc
    _ ≤ N ^ (-(1/4:ℝ)) * (ε * N^δ) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = ε * N ^ (-(1/4:ℝ) + δ) := by rw [Real.rpow_add np]; ring
    _ ≤ ε * (N^(-(0.499:ℝ)))^(0.45:ℝ) := by
      rw [← Real.rpow_mul np.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n (by norm_num [δ])) ep.le
    _ ≤ ε * p^(0.45:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) r (by norm_num)) ep.le

theorem little_o {p : ℕ → ℝ} (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(0.499:ℝ)) ≤ p n) :
    (fun n : ℕ => (n:ℝ)^(-(1/4:ℝ)) * (1 + Real.log n)^C) =o[atTop]
      (fun n => p n ^ (0.45:ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε ep
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (room C ε ep),h,
    eventually_ge_atTop 1] with n m r k
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast k
  have l := Real.log_nonneg b
  have t : 0 < p n := (Real.rpow_pos_of_pos (zero_lt_one.trans_le b) _).trans_le r
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-(1/4:ℝ)) * (1 + Real.log n)^C),
    Real.norm_of_nonneg (by positivity : 0 ≤ p n ^ (0.45:ℝ))] using m _ r

end
end CoulombR12.LaunchScales
