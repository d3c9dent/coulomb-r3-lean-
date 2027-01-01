import CoulombR12.ForceSecant.Total

/-! Uniform comparisons for the logarithmic window, including its square root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}
open ForceSecant

theorem logs : Tendsto (fun n : ℕ => probeLog n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem large : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 2 ≤ probeLog n :=
  (eventually_ge_atTop _).and (logs.eventually (eventually_ge_atTop _))

theorem window (lp : 1 ≤ probeLog n) :
    probeH n ≤ 1 ∧ Real.sqrt (probeH n) ≤ 1 ∧
    probeH n ≤ Real.sqrt (probeH n) ∧
    1 ≤ probeLog n * probeH n ∧ 1 ≤ probeLog n * Real.sqrt (probeH n) := by
  have h : 0 < probeLog n := lt_of_lt_of_le zero_lt_one lp
  have u : probeH n ≤ 1 := by
    rw [probeH,Real.rpow_neg h.le,inv_le_one₀ (Real.rpow_pos_of_pos h _)]
    exact Real.one_le_rpow lp (by norm_num)
  have s := Real.sqrt_le_one.mpr u
  have c : probeH n ≤ Real.sqrt (probeH n) := by
    have p : 0 < probeH n := Real.rpow_pos_of_pos h _
    calc
      _ = Real.sqrt (probeH n)*Real.sqrt (probeH n) := (Real.mul_self_sqrt p.le).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) s
  have g : 1 ≤ probeLog n * probeH n := by
    rw [probeH,Real.rpow_neg h.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos h _)]
    simpa using Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (4/5:ℝ) ≤ 1)
  exact ⟨u,s,c,g,g.trans (mul_le_mul_of_nonneg_left c h.le)⟩

theorem decay {c d x : ℝ} (cp : 0 ≤ c) (dp : 0 < d) (xp : 0 < x) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * probeLog n ^ m ≤ d * (n:ℝ)^x := by
  obtain ⟨k,h⟩ := bulk_exists_log_pow_le_rpow xp m (c/d) (by positivity)
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [mul_comm d,← div_le_iff₀ dp,mul_div_right_comm]
  exact h n hn

end
end CoulombR12.ForceScale
