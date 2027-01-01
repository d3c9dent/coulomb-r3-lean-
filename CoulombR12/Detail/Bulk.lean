import CoulombR12.Detail.BulkScale

/-! R12 (p:bulk). Adapted from ATG Section1.BulkProof to quantify the constants outside the small parameter and to compare the final remainder with its value at A₀ = 1. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

/-- The constant in the true bounds is chosen before γ, the arm exponent
and A₀. The remainder constant is chosen before γ. The threshold N₀
works simultaneously for all 0 < A₀ ≤ 1. -/
theorem proposition_bulk
    (B : VlasovBackground) (β : ℝ) (hβ : 0 < β)
    (Cprobe : ℝ) (hCprobe : 0 < Cprobe) :
    ∃ C : ℝ, 0 < C ∧ ∀ Cstar : ℝ, 0 < Cstar → ∃ R : ℝ, 0 < R ∧
    ∀ γ : ℝ, β < γ → γ < 1/20 →
    ∃ N₀ : ℕ,
      ∀ (N : ℕ), N₀ ≤ N → ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ 1 →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
          (ω : Ω) (s : ℝ) (P : GroupSystem N),
          IsPhysicalSystem B S ω s P →
          (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
          (∀ i j : Fin N, i ≠ j →
            (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
          probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ)
            (dyadicScaleList N γ) ω →
          bulkTreeCondition P B.T A₀ (bulkK0 β) →
          bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
          let G := bulkStrongGraph P B.T A₀ β
          (∀ i : Fin N, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
            (∀ U : Finset (Fin N),
              IsUnionOfOneOrTwoStrongComponents G U →
                FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
            (∀ (i : Fin N) (A : Finset (Fin N)),
              IsBulkAdmissible G (bulkK0 β) i A →
                ∀ t : ℝ, 0 ≤ t → t ≤ s →
                  ‖bulkRemainderIntegral B P i A t‖ ≤
                    R * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) ∧
            (∀ i : Fin N, bulkTrueBounds P s i C) := by
  classical
  let Cgm : ℝ := TestGroup.gmConst (bulkKStar β) 1 B.C0 B.Emax
  have hCgm_pos : 0 < Cgm := by
    unfold Cgm TestGroup.gmConst
    have hC0 : 0 < B.C0 := lt_of_lt_of_le zero_lt_one B.hC0
    have hE : 0 ≤ B.Emax := B.hEmax
    positivity
  let C_I : ℝ := (bulkK0 β : ℝ) * Cgm + 8 * Cprobe + 1
  let C : ℝ := Cgm + C_I + C_I + Cgm
  have hC_pos : 0 < C := by dsimp [C, C_I]; positivity
  refine ⟨C,hC_pos,?_⟩
  intro Cstar hCstar
  let Ct : ℝ := bulkTraceConst B β
  have hCt_pos : 0 < Ct := bulkTraceConst_pos B β
  let G0 : ℝ := 1 + B.L0 * Real.exp B.L0
  have hG0_pos : 0 < G0 := by
    have : 0 ≤ B.L0 * Real.exp B.L0 := mul_nonneg B.hL0 (Real.exp_pos _).le; linarith
  let Cshift : ℝ := (bulkK0 β : ℝ) * Ct
  have hCshift_nn : 0 ≤ Cshift := mul_nonneg (Nat.cast_nonneg _) hCt_pos.le
  let Cinv : ℝ := Real.sqrt Ct
  have hCinv_pos : 0 < Cinv := Real.sqrt_pos.mpr hCt_pos
  have posden : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    linarith
  let cap (A : ℝ) := 2 * (2 * ((Ct * Real.sqrt (A * (Cprobe + 1) * Real.exp (2 * Cstar)) + 1) +
    1 + 1 + Cprobe + (Cprobe + 1) * Cprobe) / (1 - Real.exp (-1)))
  refine ⟨cap 1,by dsimp [cap]; positivity,?_⟩
  intro γ hβγ hγ
  -- Choose all size thresholds using the largest permitted parameter.
  let upper : ℝ := 1
  have upper_pos : 0 < upper := one_pos
  let C_S : ℝ := Ct * Real.sqrt (upper * (Cprobe + 1) * Real.exp (2 * Cstar)) + 1
  have hCS_pos : 0 < C_S := by dsimp [C_S]; positivity
  let C_base : ℝ := C_S + 1 + 1 + Cprobe + (Cprobe + 1) * Cprobe
  have hCbase_pos : 0 < C_base := by dsimp [C_base]; positivity
  let C₂ : ℝ := 2 * C_base
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
  let C₁ : ℝ := 2 * (C₂ / (1 - Real.exp (-1)))
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  -- Helper: `probeLog N → ∞` as `N → ∞`.
  have hlog_tend : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Collect all 11 asymptotic conditions as `∀ᶠ N in atTop`.
  have hev1 : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 2 ≤ probeLog N :=
    (eventually_ge_atTop 3).and (hlog_tend.eventually (eventually_ge_atTop 2))
  have hev2 : ∀ᶠ N : ℕ in atTop, 1 / probeH N + Real.log 2 ≤ γ * probeLog N := by
    have hγpos : 0 < γ := lt_trans hβ hβγ
    have h1 : ∀ᶠ N : ℕ in atTop, (2 / γ) ^ 5 ≤ probeLog N := hlog_tend.eventually (eventually_ge_atTop _)
    have h2 : ∀ᶠ N : ℕ in atTop, 2 * Real.log 2 / γ ≤ probeLog N := hlog_tend.eventually (eventually_ge_atTop _)
    filter_upwards [hev1, h1, h2] with N ⟨_, hL2⟩ hL1 hL2'
    have hLpos : 0 < probeLog N := by linarith
    have h15 : 2 / γ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have h1h : 1 / probeH N ≤ (γ / 2) * probeLog N := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
      have hL1eq : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h15 (mul_nonneg (by positivity : 0 ≤ γ / 2) (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ)))
      calc (probeLog N) ^ (4 / 5 : ℝ)
          = ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (2 / γ) := by field_simp [ne_of_gt hγpos]
        _ ≤ ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (probeLog N) ^ (1 / 5 : ℝ) := hmul
        _ = (γ / 2) * probeLog N := by rw [mul_assoc, hL1eq]
    have hlog2 : Real.log 2 ≤ (γ / 2) * probeLog N := by
      have := mul_le_mul_of_nonneg_left hL2' (by positivity : 0 ≤ γ / 2)
      have heq : (γ / 2) * (2 * Real.log 2 / γ) = Real.log 2 := by field_simp [ne_of_gt hγpos]
      linarith
    linarith
  have hev3 := bulk_remainder_small hC₁_pos hγ
  have hev4 : ∀ᶠ N : ℕ in atTop, C₁ * Real.sqrt (probeH N) ≤ probeLog N := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop C₁)] with N ⟨_, hL2⟩ hLC1
    have hLpos : 0 < probeLog N := by linarith
    have hh_le1 : probeH N ≤ 1 := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have hsqh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.mpr hh_le1
    nlinarith [hC₁_pos]
  have hev5 : ∀ᶠ N : ℕ in atTop,
      ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤
        (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 * probeH N := by
    let K5 : ℝ := ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) + (bulkK0 β : ℝ) * Real.exp (2 * Cstar)
    have hK5_nn : 0 ≤ K5 := by dsimp [K5]; positivity
    obtain ⟨N5, hN5⟩ := bulk_exists_log_pow_le_rpow (a := 2 * γ) (by linarith) 6 K5 hK5_nn
    filter_upwards [hev1, eventually_ge_atTop N5] with N ⟨hN3, hL2⟩ hN5'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have hhpos : 0 < probeH N := probeH_pos (by omega)
    have hpow_rhs : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 = (N : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) 2, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_one_add' hNpos.le (by push_cast; linarith)]
      congr 1; push_cast; ring
    have hL45 : (probeLog N) ^ (4 / 5 : ℝ) ≤ probeLog N := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
    have hLHS_le : (((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5) * (probeLog N) ^ (4 / 5 : ℝ) ≤
        K5 * (probeLog N) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (probeLog N) ^ 5 := one_le_pow₀ hL1
      have h2 : probeLog N ≤ (probeLog N) ^ 5 := by
        calc probeLog N = (probeLog N) ^ 1 := (pow_one _).symm
          _ ≤ (probeLog N) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      have h3 : ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
          (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤ K5 * (probeLog N) ^ 5 := by
        dsimp [K5]
        have he_nn : 0 ≤ Real.exp (2 * Cstar) := (Real.exp_pos _).le
        have hk_nn : 0 ≤ (2 * bulkK0 β : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hk_nn, mul_le_mul_of_nonneg_left h2 he_nn]
      calc _ ≤ (K5 * (probeLog N) ^ 5) * probeLog N :=
            mul_le_mul h3 hL45 (Real.rpow_nonneg hLpos.le _) (by positivity)
        _ = K5 * (probeLog N) ^ 6 := by ring
    rw [hpow_rhs]; unfold probeH; rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    exact hLHS_le.trans (by simpa [probeLog] using hN5 N hN5')
  have hev6 : ∀ᶠ N : ℕ in atTop,
      Ct * Real.sqrt (upper * probeLog N / (N : ℝ)) *
        (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) ≤
        1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    obtain ⟨N6, hN6⟩ := bulk_strongTerm_absorption (β := β) (γ := γ) (A₀ := upper) (Cstar := Cstar)
      (Ct := Ct) (C := 1) hβ hβγ upper_pos.le hCstar.le hCt_pos.le one_pos
    filter_upwards [eventually_ge_atTop N6] with N hN
    exact hN6 N hN _ le_rfl
  have hev7 : ∀ᶠ N : ℕ in atTop,
      G0 * C₁ * probeLog N * Real.sqrt (probeH N) * probeH N ≤ 1 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop ((G0 * C₁) ^ 5))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    have hhpos : 0 < probeH N := probeH_pos (by omega)
    have hL15 : G0 * C₁ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hprod : probeLog N * Real.sqrt (probeH N) * probeH N = (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      unfold probeH
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le, ← Real.rpow_one_add' hLpos.le (by norm_num),
        ← Real.rpow_add hLpos]
      congr 1; norm_num
    rw [show G0 * C₁ * probeLog N * Real.sqrt (probeH N) * probeH N =
      (G0 * C₁) * (probeLog N * Real.sqrt (probeH N) * probeH N) by ring, hprod,
      Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
    exact hL15
  have hev8 : ∀ᶠ N : ℕ in atTop, G0 * Cshift * Cinv * upper / probeLog N ≤ 1 / 4 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop (4 * G0 * Cshift * Cinv * upper))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    rw [div_le_iff₀ hLpos]; linarith
  have hev9 : ∀ᶠ N : ℕ in atTop,
      12 * G0 * C₁ * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ) ≤ 1 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop ((12 * G0 * C₁ * Cprobe) ^ 5))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    have hL15 : 12 * G0 * C₁ * Cprobe ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hprod : probeLog N * (probeH N) ^ (3 / 2 : ℝ) = (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      unfold probeH
      rw [← Real.rpow_mul hLpos.le, ← Real.rpow_one_add' hLpos.le (by norm_num)]
      congr 1; norm_num
    rw [show 12 * G0 * C₁ * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ) =
      (12 * G0 * C₁ * Cprobe) * (probeLog N * (probeH N) ^ (3 / 2 : ℝ)) by ring, hprod,
      Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
    exact hL15
  have hev10 : ∀ᶠ N : ℕ in atTop,
      12 * G0 * (8 * Cshift * upper * Real.sqrt (upper * probeLog N) * probeLog N *
        (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) ≤
      1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    let K10 : ℝ := 12 * G0 * (8 * Cshift * upper * Real.sqrt upper * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar)))
    have hK10_nn : 0 ≤ K10 := by dsimp [K10]; positivity
    obtain ⟨N10, hN10⟩ := bulk_exists_log_pow_le_rpow (a := γ + β / 2) (by linarith) 3 K10 hK10_nn
    filter_upwards [hev1, eventually_ge_atTop N10] with N ⟨hN3, hL2⟩ hN10'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have hsqrt_eq : Real.sqrt (upper * probeLog N) = Real.sqrt upper * Real.sqrt (probeLog N) :=
      Real.sqrt_mul upper_pos.le _
    have hLpow : Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ) ≤ (probeLog N) ^ 3 := by
      have h1 : Real.sqrt (probeLog N) ≤ probeLog N := by
        calc Real.sqrt (probeLog N) ≤ Real.sqrt ((probeLog N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = probeLog N := Real.sqrt_sq hLpos.le
      have h2 : (probeLog N) ^ (2 / 5 : ℝ) ≤ probeLog N := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_right h1 hLpos.le) h2 (Real.rpow_nonneg hLpos.le _) (by positivity)
      linarith [show probeLog N * probeLog N * probeLog N = (probeLog N) ^ 3 by ring]
    have hsqrt_h : Real.sqrt (probeH N) = ((probeLog N) ^ (2 / 5 : ℝ))⁻¹ := by
      unfold probeH; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le,
        show -(4 / 5 : ℝ) * (1 / 2 : ℝ) = -(2 / 5 : ℝ) by norm_num, Real.rpow_neg hLpos.le]
    rw [hsqrt_h, one_mul ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hNpow : (N : ℝ) ^ (-(1 + β) / 2) * (N : ℝ) ^ (γ + β / 2) = (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hLHS : 12 * G0 * (8 * Cshift * upper * Real.sqrt (upper * probeLog N) * probeLog N *
          (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) *
          (probeLog N) ^ (2 / 5 : ℝ) =
        (K10 * (Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ))) *
          ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by
      rw [hsqrt_eq]; dsimp [K10]; ring
    rw [hLHS]
    calc (K10 * (Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ))) *
            ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N)
        ≤ (K10 * (probeLog N) ^ 3) * ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by gcongr
      _ ≤ (N : ℝ) ^ (γ + β / 2) * ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by
            have := hN10 N hN10'; unfold probeLog; gcongr
      _ = ((N : ℝ) ^ (-(1 + β) / 2) * (N : ℝ) ^ (γ + β / 2)) * probeLog N := by ring
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N := by rw [hNpow]
  have hev11 : ∀ᶠ N : ℕ in atTop,
      (1 / probeH N + 1) * (2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) ≤ 1 := by
    obtain ⟨N11, hN11⟩ := bulk_exists_log_pow_le_rpow (a := 1 / 3) (by norm_num) 1 (4 * C_S / C₁) (by positivity)
    filter_upwards [hev1, hev3, eventually_ge_atTop N11] with N ⟨hN3, hL2⟩ h3 hN11'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have h1h : 1 / probeH N + 1 ≤ 2 * probeLog N := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
      have : (probeLog N) ^ (4 / 5 : ℝ) ≤ probeLog N := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
      linarith
    have hrho_le : 2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 ≤
        (2 * C_S / C₁) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * C_S / C₁)
      have heq : (2 * C_S / C₁) * (C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) =
          2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 := by
        field_simp [ne_of_gt hC₁_pos]
      rwa [heq] at h
    calc (1 / probeH N + 1) * (2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1)
        ≤ (2 * probeLog N) * ((2 * C_S / C₁) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul h1h hrho_le (by have := bulkRho_nonneg (N := N) (γ := γ) (t := 1) (by omega); positivity) (by positivity)
      _ = ((4 * C_S / C₁) * probeLog N) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
          have := hN11 N hN11'; simp only [pow_one] at this; unfold probeLog; gcongr
      _ = 1 := by rw [← Real.rpow_add hNpos]; norm_num
  -- Combine all 11 eventual conditions to obtain `N₀`.
  have hall := (((((((((hev1.and hev2).and hev3).and hev4).and hev5).and hev6).and
    hev7).and hev8).and hev9).and hev10).and hev11
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀,?_⟩
  intro N hN A₀ hA₀ hA₀1 Ω _ S ω s P hP hSupport hSep0 hgood htree harm G
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN3, hL2⟩, hscale⟩, hsmall1⟩, hRsmall1⟩, hcard_abs⟩, hstrong_abs⟩,
    hg0_abs⟩, hε_abs⟩, hsec1_abs⟩, hsec2_abs⟩, hI11⟩ := hN₀ N hN
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hN1 : 1 < N := by omega
  have hhpos : 0 < probeH N := probeH_pos hN1
  have hLpos : 0 < probeLog N := by linarith
  have hh_le1 : probeH N ≤ 1 := by
    unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  -- Transfer the parameter-dependent estimates, retaining the actual
  -- strong graph, tree condition and arm condition at A₀.
  have au : A₀ ≤ upper := hA₀1
  have cs_le : Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar)) + 1 ≤ C_S := by
    unfold C_S
    gcongr
  have hstrong_abs :
      Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) ≤
        1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    apply le_trans _ hstrong_abs
    gcongr
  have hε_abs : G0 * Cshift * Cinv * A₀ / probeLog N ≤ 1 / 4 := by
    apply le_trans _ hε_abs
    gcongr
  have hsec2_abs :
      12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
        (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) ≤
      1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    apply le_trans _ hsec2_abs
    gcongr
  -- Item 1: Strong component size bound.
  have hcomp : ∀ i : Fin N, (bulkStrongComponent G i).card ≤ bulkK0 β :=
    bulkStrongComponent_card_le P B.T A₀ β (by rw [hPN]; exact_mod_cast hN1) hβ htree
  -- Item 3: Global remainder bound via Step 3 + continuity bootstrap!
  have hrem_global : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t :=
    bulk_continuity_bootstrap hP (β := β) (γ := γ) (A₀ := A₀) (C₂ := C₂) hN1 hC₂_pos
      (fun σ hσ0 hσs hremσ i A hAdm a b ha hab hbσ hlen => by
        have hstep := (bulk_step3_short_interval hP hβ hβγ hγ hCstar hA₀ hCprobe hC₁_pos.le
          hSupport hSep0 hgood htree harm hN3 hL2 hscale hsmall1 hRsmall1
          hcard_abs hstrong_abs hg0_abs hε_abs hsec1_abs hsec2_abs hσ0 hσs hremσ
          i A hAdm a b ha hab hbσ hlen).1
        apply hstep.trans
        unfold C₂ C_base
        gcongr)
  have hsmall_s : C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (bulkRho_le_of_le hN1 (hsT.trans B.hT_le_one)) (by positivity)).trans hsmall1
  -- Item 2: Unions of one or two strong components form test groups on `[0, s]`.
  have hTestGroups : ∀ U : Finset (Fin N),
      IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s (bulkKStar β) U :=
    fun U hU => formsBulkTestGroupOn_of_remainderBound hP hN3 hU hcomp hC₁_pos.le
      hrem_global hsmall_s hSupport hSep0
  -- Item 4: True bounds `bulkTrueBounds P s i C` for every `i : Fin N`.
  have hTrue : ∀ i : Fin N, bulkTrueBounds P s i C := by
    intro i
    -- (a) `bulkSupOn (‖P.x i t‖ + ‖P.v i t‖) s ≤ Cgm` via `TG` on `comp(i) ∪ comp(i)`.
    obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0, hTGEmax, hTGG, hTGcls,
      hxagree, hvagree, _, _⟩ := hTestGroups (bulkStrongComponent G i ∪ bulkStrongComponent G i) ⟨i, i, rfl⟩
    obtain ⟨a0, hea0⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    have hapr := TG.apriori_bounds hmle
    have hCgm_eq : TestGroup.gmConst (bulkKStar β) TG.G TG.C₀ TG.Emax = Cgm := by
      simp [Cgm, hTGG, hTGC0, hTGEmax]
    rw [hCgm_eq] at hapr
    have hsup_xv : bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) s ≤ Cgm := by
      unfold bulkSupOn
      refine csSup_le ⟨‖P.x i 0‖ + ‖P.v i 0‖, 0, ⟨le_rfl, hs0⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have htJ : t ∈ TG.J := by rw [GroupSystem.J, hTGt0, hTGt1]; exact ht
      rw [← hea0, ← hxagree a0 t ht, ← hvagree a0 t ht]
      exact hapr.1 a0 t htJ
    -- (b) `bulkMaxPairInverseSep P i s ≤ Cgm` via `TG` on `comp(i) ∪ comp(j)` for each `j ≠ i`.
    have hmax_inv : bulkMaxPairInverseSep P i s ≤ Cgm := by
      unfold bulkMaxPairInverseSep
      by_cases hne : ({x : ℝ | ∃ j : Fin N, j ≠ i ∧ ∃ t ∈ Icc (0 : ℝ) s, x = (P.N * P.r i j t)⁻¹}).Nonempty
      · refine csSup_le hne ?_
        rintro _ ⟨j, hji, t, ht, rfl⟩
        obtain ⟨m', e', TG', _, hmle', hmem', hTGt0', hTGt1', hTGN', _, hTGC0', hTGEmax', hTGG', hTGcls',
          hxagree', _, _, _⟩ := hTestGroups (bulkStrongComponent G i ∪ bulkStrongComponent G j) ⟨i, j, rfl⟩
        obtain ⟨ai, hai⟩ := (hmem' i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
        obtain ⟨aj, haj⟩ := (hmem' j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
        have hsim' : TG'.sim ai aj := ⟨by simp [hTGcls'], fun h => hji (by rw [← hai, ← haj, h])⟩
        have hapr' := TG'.apriori_bounds hmle'
        have hCgm_eq' : TestGroup.gmConst (bulkKStar β) TG'.G TG'.C₀ TG'.Emax = Cgm := by
          simp [Cgm, hTGG', hTGC0', hTGEmax']
        rw [hCgm_eq'] at hapr'
        have hr_eq : TG'.r ai aj t = P.r i j t := by
          unfold GroupSystem.r; rw [hxagree' ai t ht, hxagree' aj t ht, hai, haj]
        have htJ' : t ∈ TG'.J := by rw [GroupSystem.J, hTGt0', hTGt1']; exact ht
        simpa [hTGN', hr_eq] using hapr'.2.2.1 ai aj hsim' t htJ'
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hCgm_pos.le
    -- (c) `∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc 0 s) ≤ C_I`.
    have hsum_I : ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) ≤ C_I := by
      let A : Finset (Fin N) := bulkStrongNeighbors G i
      have hAdmA : IsBulkAdmissible G (bulkK0 β) i A := isBulkAdmissible_bulkStrongNeighbors G β hβ hcomp i
      have hpart : Finset.univ.erase i = A ∪ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
        constructor
        · intro hji; by_cases hjA : j ∈ A; exact Or.inl hjA; exact Or.inr ⟨hjA, hji⟩
        · rintro (hjA | ⟨_, hji⟩)
          · exact fun h => hAdmA.1 (h ▸ hjA)
          · exact hji
      have hdisj : Disjoint A (Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i)) := by
        rw [Finset.disjoint_left]; intro j hjA h2; exact (Finset.mem_filter.mp h2).2.1 hjA
      rw [hpart, Finset.sum_union hdisj]
      -- Strong neighbors `j ∈ A`: each has `P.I_int i j (Icc 0 s) ≤ Cgm`.
      have hA_sum : ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) s) ≤ (bulkK0 β : ℝ) * Cgm := by
        have hterm : ∀ j ∈ A, P.I_int i j (Icc (0 : ℝ) s) ≤ Cgm := by
          intro j hj
          have hAdj : G.Adj i j := (Finset.mem_filter.mp hj).2
          have hjU : j ∈ bulkStrongComponent G i ∪ bulkStrongComponent G i :=
            Finset.mem_union_left _ ((mem_bulkStrongComponent G i j).mpr hAdj.reachable)
          obtain ⟨aj, haj⟩ := (hmem j).mp hjU
          have hsim : TG.sim a0 aj := ⟨by simp [hTGcls], fun h => G.ne_of_adj hAdj (by rw [← hea0, ← haj, h])⟩
          have hIeq : P.I_int i j (Icc (0 : ℝ) s) = TG.I_int a0 aj TG.J := by
            unfold GroupSystem.I_int TestGroup.I_int
            rw [GroupSystem.J, hTGt0, hTGt1, hTGN]
            congr 1
            refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            have hr : TG.r a0 aj t = P.r i j t := by
              unfold GroupSystem.r; rw [hxagree a0 t ht, hxagree aj t ht, hea0, haj]
            rw [hr]
          rw [hIeq]; exact hapr.2.2.2 a0 aj hsim
        have hAsub : A ⊆ bulkStrongComponent G i := fun j hj =>
          (mem_bulkStrongComponent G i j).mpr (Finset.mem_filter.mp hj).2.reachable
        have hAcard : (A.card : ℝ) ≤ (bulkK0 β : ℝ) := by
          exact_mod_cast (Finset.card_le_card hAsub).trans (hcomp i)
        calc ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) s)
            ≤ ∑ _j ∈ A, Cgm := Finset.sum_le_sum hterm
          _ = (A.card : ℝ) * Cgm := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (bulkK0 β : ℝ) * Cgm := mul_le_mul_of_nonneg_right hAcard hCgm_pos.le
      -- Remaining `j ∉ A ∧ j ≠ i`: cover `[0, s]` by `M = ⌈s / h⌉` intervals of length `≤ h`.
      have hoffA_sum : ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), P.I_int i j (Icc (0 : ℝ) s) ≤
          8 * Cprobe + 1 := by
        let M : ℕ := Nat.ceil (s / probeH N)
        let a_k : ℕ → ℝ := fun k => min s ((k : ℝ) * probeH N)
        have ha_mono : ∀ k, a_k k ≤ a_k (k + 1) := fun k =>
          min_le_min le_rfl (by push_cast; nlinarith [hhpos])
        have ha_nn : ∀ k, 0 ≤ a_k k := fun k => le_min hs0 (by positivity)
        have ha_le_s : ∀ k, a_k k ≤ s := fun k => min_le_left _ _
        have ha_len : ∀ k, a_k (k + 1) - a_k k ≤ probeH N := by
          intro k; dsimp [a_k]
          by_cases h1 : s ≤ (k : ℝ) * probeH N
          · have h2 : s ≤ ((k + 1 : ℕ) : ℝ) * probeH N := by push_cast; nlinarith [hhpos]
            rw [min_eq_left h1, min_eq_left h2]; linarith
          · push Not at h1
            rw [min_eq_right h1.le]
            have : min s (((k + 1 : ℕ) : ℝ) * probeH N) ≤ ((k + 1 : ℕ) : ℝ) * probeH N := min_le_right _ _
            push_cast at this ⊢; linarith
        have haM : a_k M = s := by
          dsimp [a_k]; apply min_eq_left
          have h := Nat.le_ceil (s / probeH N)
          have h1 := mul_le_mul_of_nonneg_right h hhpos.le
          rwa [div_mul_cancel₀ _ (ne_of_gt hhpos)] at h1
        have hI_cover : ∀ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
            P.I_int i j (Icc (0 : ℝ) s) ≤ ∑ k ∈ Finset.range M, P.I_int i j (Icc (a_k k) (a_k (k + 1))) := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_filter.mp hj).2.2
          have hint : IntegrableOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc (0 : ℝ) s) volume :=
            integrableOn_inv_bulkR_Icc hP hji.symm hs0 le_rfl
          have hsub_u : ∀ k : ℕ, P.I_int i j (Icc (0 : ℝ) (a_k k)) ≤
              ∑ m ∈ Finset.range k, P.I_int i j (Icc (a_k m) (a_k (m + 1))) := by
            intro k
            induction k with
            | zero =>
              have h0 : a_k 0 = 0 := by simp [a_k, hs0]
              rw [h0]; simp [GroupSystem.I_int]
            | succ k ih =>
              rw [Finset.sum_range_succ]
              have hsplit_I : P.I_int i j (Icc (0 : ℝ) (a_k (k + 1))) =
                  P.I_int i j (Icc (0 : ℝ) (a_k k)) + P.I_int i j (Icc (a_k k) (a_k (k + 1))) := by
                unfold GroupSystem.I_int
                rw [← mul_add]; congr 1
                rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_nn (k + 1)),
                  ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_nn k),
                  ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_mono k)]
                have hint_s : IntervalIntegrable (fun t => (P.r i j t ^ 2)⁻¹) volume (0 : ℝ) s := by
                  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0]; exact hint
                exact (intervalIntegral.integral_add_adjacent_intervals
                  (hint_s.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨le_rfl, hs0⟩)
                    (by rw [uIcc_of_le hs0]; exact ⟨ha_nn k, ha_le_s k⟩)))
                  (hint_s.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨ha_nn k, ha_le_s k⟩)
                    (by rw [uIcc_of_le hs0]; exact ⟨ha_nn (k + 1), ha_le_s (k + 1)⟩)))).symm
              linarith
          simpa [haM] using hsub_u M
        have hM_le : (M : ℝ) ≤ 1 / probeH N + 1 := by
          have h1 : (M : ℝ) < s / probeH N + 1 := Nat.ceil_lt_add_one (div_nonneg hs0 hhpos.le)
          have h2 : s / probeH N ≤ 1 / probeH N := div_le_div_of_nonneg_right (hsT.trans B.hT_le_one) hhpos.le
          linarith
        calc ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), P.I_int i j (Icc (0 : ℝ) s)
            ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
                ∑ k ∈ Finset.range M, P.I_int i j (Icc (a_k k) (a_k (k + 1))) := Finset.sum_le_sum hI_cover
          _ = ∑ k ∈ Finset.range M, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
                P.I_int i j (Icc (a_k k) (a_k (k + 1))) := Finset.sum_comm
          _ ≤ ∑ k ∈ Finset.range M, (4 * Cprobe * probeH N +
                (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hstep_k := (bulk_step3_short_interval hP hβ hβγ hγ hCstar hA₀ hCprobe hC₁_pos.le
                hSupport hSep0 hgood htree harm hN3 hL2 hscale hsmall1 hRsmall1
                hcard_abs hstrong_abs hg0_abs hε_abs hsec1_abs hsec2_abs hs0 le_rfl hrem_global
                i A hAdmA (a_k k) (a_k (k + 1)) (ha_nn k) (ha_mono k) (ha_le_s (k + 1)) (ha_len k)).2
              have hrho_le : bulkRho N γ (a_k (k + 1)) ≤ bulkRho N γ 1 :=
                bulkRho_le_of_le hN1 ((ha_le_s (k + 1)).trans (hsT.trans B.hT_le_one))
              have hrho := bulkRho_nonneg (N := N) (γ := γ) (t := a_k (k + 1)) (by omega)
              apply hstep_k.trans
              gcongr
          _ = (M : ℝ) * (4 * Cprobe * probeH N) +
                (M : ℝ) * ((2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
          _ ≤ (1 / probeH N + 1) * (4 * Cprobe * probeH N) +
                (1 / probeH N + 1) * ((2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              have hnn1 : 0 ≤ 4 * Cprobe * probeH N := by positivity
              have hnn2 : 0 ≤ (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 := by
                have := bulkRho_nonneg (N := N) (γ := γ) (t := 1) (by omega); positivity
              exact add_le_add (mul_le_mul_of_nonneg_right hM_le hnn1) (mul_le_mul_of_nonneg_right hM_le hnn2)
          _ ≤ 8 * Cprobe + 1 := by
              have h1 : (1 / probeH N + 1) * (4 * Cprobe * probeH N) = 4 * Cprobe * (1 + probeH N) := by
                field_simp [ne_of_gt hhpos]
              rw [h1]
              nlinarith [hh_le1, hCprobe, hI11]
      dsimp [C_I]; linarith
    -- (d) Total variation bound + `BoundedVariationOn`.
    obtain ⟨hbv, htv⟩ := bulk_totalVariation_le_sum_I_int hP i
    refine ⟨hbv, ?_⟩
    unfold bulkTrueBoundsLHS
    dsimp [C]
    linarith [hsup_xv, hmax_inv, hsum_I, htv]
  refine ⟨hcomp, hTestGroups, ?_, hTrue⟩
  intro i A hA t ht hts
  exact hrem_global i A hA t ht hts

end
end CoulombR12.Detail
