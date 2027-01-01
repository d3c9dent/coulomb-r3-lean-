import CoulombR3.Section1.BulkProof

/-! Scale bounds for the prefix comparison before and after the bootstrap. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem bulk_remainder_small {C₁ γ : ℝ} (hC₁_pos : 0 < C₁) (hγ : γ < 1/20) :
    ∀ᶠ N : ℕ in atTop,
      C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  -- Helper: `probeLog N → ∞` as `N → ∞`.
  have hlog_tend : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Helper: `exp (L^(4/5)) ≤ N^ε` for any `ε > 0` and large `N`.
  have hexp_subpoly : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.exp (1 / probeH N) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    have hevL : ∀ᶠ N : ℕ in atTop, max 2 (ε⁻¹ ^ 5) ≤ probeLog N :=
      hlog_tend.eventually (eventually_ge_atTop _)
    filter_upwards [hevL, eventually_ge_atTop 3] with N hL hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL2 : 2 ≤ probeLog N := (le_max_left _ _).trans hL
    have hLpos : 0 < probeLog N := by linarith
    have hLε : ε⁻¹ ^ 5 ≤ probeLog N := (le_max_right _ _).trans hL
    have hL15 : ε⁻¹ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hLε (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have h1h_eq : 1 / probeH N = (probeLog N) ^ (4 / 5 : ℝ) := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
    have h1h_le : 1 / probeH N ≤ ε * probeLog N := by
      rw [h1h_eq]
      have hmul := mul_le_mul_of_nonneg_left hL15 (mul_nonneg hε.le (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ)))
      have hL1 : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
        rw [← Real.rpow_add hLpos]; norm_num
      calc (probeLog N) ^ (4 / 5 : ℝ)
          = (ε * (probeLog N) ^ (4 / 5 : ℝ)) * ε⁻¹ := by field_simp [ne_of_gt hε]
        _ ≤ (ε * (probeLog N) ^ (4 / 5 : ℝ)) * (probeLog N) ^ (1 / 5 : ℝ) := hmul
        _ = ε * ((probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ)) := by ring
        _ = ε * probeLog N := by rw [hL1]
    calc Real.exp (1 / probeH N)
        ≤ Real.exp (ε * probeLog N) := Real.exp_le_exp.mpr h1h_le
      _ = (N : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hNpos]; unfold probeLog; ring_nf
  have hev1 : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 2 ≤ probeLog N :=
    (eventually_ge_atTop 3).and (hlog_tend.eventually (eventually_ge_atTop 2))
  have hgap : 0 < (1 / 6 : ℝ) - γ := by linarith
  obtain ⟨N_a, hNa⟩ := bulk_exists_log_pow_le_rpow (a := ((1 / 6 : ℝ) - γ) / 2) (by linarith) 1 C₁ hC₁_pos.le
  filter_upwards [hev1, hexp_subpoly (((1 / 6 : ℝ) - γ) / 2) (by linarith), eventually_ge_atTop N_a] with N ⟨hN3, hL2⟩ hexp hN_a
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < probeLog N := by linarith
  have hh_le1 : probeH N ≤ 1 := by
    unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hsqh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.mpr hh_le1
  have hC1L : C₁ * probeLog N ≤ (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2) := by
    simpa [probeLog] using hNa N hN_a
  unfold bulkRho
  calc C₁ * probeLog N * Real.sqrt (probeH N) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * Real.exp (1 / probeH N))
      ≤ (C₁ * probeLog N * 1) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2)) := by
        gcongr
    _ ≤ (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2)) := by
        rw [mul_one]; gcongr
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring

end
end CoulombR12.Detail
