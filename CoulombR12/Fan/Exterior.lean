import CoulombR12.Fan.Present
import CoulombR3.Section2.FanPhysical

/-! Gronwall bounds for the R12 coarse probe and for nonexceptional vertices. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

lemma fan_inner_factor {N : ℝ} (hN : 0 < N) :
    inner N = N ^ (-(1 / 2 : ℝ) + γ₀) * N ^ γ₀ := by
  unfold inner
  rw [← Real.rpow_add hN]
  congr 1
  ring

/-- The Gronwall factor in `(eq:shift)` is at most `b₀` on `[0, 1]` for every large `N`. -/
theorem eventually_fan_shift_le_inner (C1 L0 : ℝ) (hC1 : 0 ≤ C1) (hL0 : 0 ≤ L0) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 + L0 * Real.exp L0) * C1 * probeLog N * Real.sqrt (probeH N) * probeH N *
        bulkRho N γ₀ t ≤ inner (N : ℝ) := by
  let K : ℝ := (1 + L0 * Real.exp L0) * C1
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKdef : K = (1 + L0 * Real.exp L0) * C1 := rfl
  let M : ℝ := max 1 (max ((2 / γ₀) ^ (5 : ℕ)) (2 * Real.log (K + 1) / γ₀))
  refine ⟨max 3 (Nat.ceil (Real.exp M)), le_max_left _ _, ?_⟩
  intro N hN t _ht0 ht1
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNlt : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNexp : Real.exp M ≤ (N : ℝ) := by
    have hceil : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (Real.exp M) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 (Nat.ceil (Real.exp M))) hN
    exact hceil.trans hcast
  have hlogM : M ≤ probeLog N := by
    rw [probeLog]
    exact (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hlog1 : (1 : ℝ) ≤ probeLog N := le_trans (le_max_left _ _) hlogM
  have hbig : (2 / γ₀) ^ (5 : ℕ) ≤ probeLog N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right (1 : ℝ) _) hlogM)
  have hlogterm : 2 * Real.log (K + 1) / γ₀ ≤ probeLog N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right (1 : ℝ) _) hlogM)
  have hfifth : ((2 / γ₀) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) = γ₀ / 2 := by
    rw [← Real.rpow_natCast (2 / γ₀) 5,
      ← Real.rpow_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ₀_pos.le)]
    have hcoe : ((5 : ℕ) : ℝ) * (-(1 / 5 : ℝ)) = -1 := by norm_num
    rw [hcoe, Real.rpow_neg_one]
    field_simp [γ₀_pos.ne']
  have hdec : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ γ₀ / 2 := by
    have hpos5 : 0 < (2 / γ₀) ^ (5 : ℕ) :=
      pow_pos (div_pos (by norm_num) γ₀_pos) 5
    calc (probeLog N) ^ (-(1 / 5 : ℝ))
        ≤ ((2 / γ₀) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos5 hbig (by norm_num)
      _ = γ₀ / 2 := hfifth
  have hpow : (probeLog N) ^ ((4 : ℝ) / 5) ≤ (γ₀ / 2) * probeLog N := by
    have hsplit : (probeLog N) ^ ((4 : ℝ) / 5) =
        probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      have hsum : (4 : ℝ) / 5 = 1 + -(1 / 5 : ℝ) := by ring
      calc (probeLog N) ^ ((4 : ℝ) / 5)
          = (probeLog N) ^ (1 + -(1 / 5 : ℝ)) := by rw [hsum]
        _ = (probeLog N) ^ (1 : ℝ) * (probeLog N) ^ (-(1 / 5 : ℝ)) :=
            Real.rpow_add (probeLog_pos hNlt) _ _
        _ = probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
    calc (probeLog N) ^ ((4 : ℝ) / 5)
        = probeLog N * (probeLog N) ^ (-(1 / 5 : ℝ)) := hsplit
      _ ≤ probeLog N * (γ₀ / 2) :=
          mul_le_mul_of_nonneg_left hdec (probeLog_pos hNlt).le
      _ = (γ₀ / 2) * probeLog N := by ring
  have hunit : (γ₀ / 2) * ((2 : ℝ) / γ₀) = 1 := by
    field_simp [γ₀_pos.ne']
  have hlogK : Real.log (K + 1) ≤ (γ₀ / 2) * probeLog N := by
    have hmul : (γ₀ / 2) * (2 * Real.log (K + 1) / γ₀) =
        ((γ₀ / 2) * ((2 : ℝ) / γ₀)) * Real.log (K + 1) := by ring
    rw [hunit, one_mul] at hmul
    calc Real.log (K + 1)
        = (γ₀ / 2) * (2 * Real.log (K + 1) / γ₀) := hmul.symm
      _ ≤ (γ₀ / 2) * probeLog N :=
          mul_le_mul_of_nonneg_left hlogterm (div_nonneg γ₀_pos.le (by norm_num))
  have hExp : (K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) ≤ (N : ℝ) ^ γ₀ := by
    have hlog_le : Real.log ((K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5))) ≤
        Real.log ((N : ℝ) ^ γ₀) := by
      have hK1 : K + 1 ≠ 0 := by linarith
      simp only [probeLog] at hpow hlogK
      rw [Real.log_mul hK1 (Real.exp_ne_zero _), Real.log_exp, Real.log_rpow hNpos, probeLog]
      linarith
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hNpos _)).mp hlog_le
  have hinvh : (probeH N)⁻¹ = (probeLog N) ^ ((4 : ℝ) / 5) := by
    unfold probeH
    rw [Real.rpow_neg (probeLog_pos hNlt).le, inv_inv]
  have hexp_le : Real.exp (t / probeH N) ≤ Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (probeH_pos hNlt)]
    have hone : (probeLog N) ^ ((4 : ℝ) / 5) * probeH N = 1 := by
      rw [← hinvh, inv_mul_cancel₀ (probeH_pos hNlt).ne']
    rw [hone]
    exact ht1
  have hinv1 : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by norm_num)
  have hLnn : 0 ≤ (probeLog N) ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_nonneg (probeLog_pos hNlt).le _
  have hcoeff : K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) ≤
      (N : ℝ) ^ γ₀ := by
    calc K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N)
        ≤ K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hK hLnn)
      _ ≤ K * 1 * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hinv1 hK
      _ = K * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by ring
      _ ≤ (K + 1) * Real.exp ((probeLog N) ^ ((4 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
      _ ≤ (N : ℝ) ^ γ₀ := hExp
  have hrewrite : K * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ₀ t =
      K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) := by
    calc K * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ₀ t
        = K * (probeLog N * Real.sqrt (probeH N) * probeH N) * bulkRho N γ₀ t := by ring
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) * bulkRho N γ₀ t := by
          rw [fan_shift_prefactor hNlt]
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) * Real.exp (t / probeH N)) := by
          rw [bulkRho]
      _ = K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
            (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) := by ring
  have hNnn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) := Real.rpow_nonneg hNpos.le _
  rw [← hKdef]
  rw [hrewrite]
  calc K * (probeLog N) ^ (-(1 / 5 : ℝ)) * Real.exp (t / probeH N) *
        (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀)
      ≤ (N : ℝ) ^ γ₀ * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) :=
        mul_le_mul_of_nonneg_right hcoeff hNnn
    _ = inner (N : ℝ) := by
        rw [fan_inner_factor hNpos]
        ring

/-- For large `N`, the remainder density in `(eq:shift)` is at most `N^{-1/3}` on `[0, 1]`. -/
theorem eventually_fan_bulk_small (C1 : ℝ) (hC1 : 0 ≤ C1) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ t ≤
        (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hν : (0 : ℝ) < (1 / 6 : ℝ) - 3 * γ₀ := by
    unfold γ₀
    norm_num
  obtain ⟨A, _, hEv⟩ :=
    eventually_const_mul_rpow_le (μ := 0) (ν := (1 / 6 : ℝ) - 3 * γ₀) (C := C1) hν hC1
  obtain ⟨Nlog, _, hlog⟩ := eventually_log_le_inner_power
  let thresh : ℝ := max ((1 / γ₀) ^ (5 : ℕ)) (max A Nlog)
  refine ⟨max 3 (Nat.ceil (Real.exp thresh)), le_max_left _ _, ?_⟩
  intro N hN t _ht0 ht1
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNlt : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNexp : Real.exp thresh ≤ (N : ℝ) := by
    have hceil : Real.exp thresh ≤ (Nat.ceil (Real.exp thresh) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (Real.exp thresh) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 _) hN
    exact hceil.trans hcast
  have hlogM : thresh ≤ probeLog N := by
    rw [probeLog]
    exact (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hfifth_le : (1 / γ₀) ^ (5 : ℕ) ≤ probeLog N :=
    le_trans (le_max_left _ _) hlogM
  have hlog_le_N : probeLog N ≤ (N : ℝ) := by
    rw [probeLog]
    have h := Real.add_one_le_exp (Real.log (N : ℝ))
    rw [Real.exp_log hNpos] at h
    linarith
  have hAle : A ≤ (N : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogM)).trans hlog_le_N
  have hNlog_le : Nlog ≤ (N : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogM)).trans hlog_le_N
  have hC_le : C1 ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 3 * γ₀) := by
    simpa [Real.rpow_zero] using hEv (N : ℝ) hAle
  have hlogγ : probeLog N ≤ (N : ℝ) ^ γ₀ := hlog (N : ℝ) hNlog_le
  have hprod : C1 * probeLog N ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * γ₀) := by
    calc C1 * probeLog N
        ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 3 * γ₀) * (N : ℝ) ^ γ₀ :=
          mul_le_mul hC_le hlogγ (probeLog_pos hNlt).le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * γ₀) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
  have hinvγ : 0 < 1 / γ₀ := div_pos one_pos γ₀_pos
  have hone5 : (1 : ℝ) ≤ (1 / γ₀) ^ (5 : ℕ) := by
    have hbase : (1 : ℝ) ≤ 1 / γ₀ := by
      rw [one_le_div γ₀_pos]
      unfold γ₀
      norm_num
    exact one_le_pow₀ hbase
  have hsqrt : Real.sqrt (probeH N) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    unfold probeH
    exact Real.rpow_le_one_of_one_le_of_nonpos (hone5.trans hfifth_le) (by norm_num)
  have hinv : (probeLog N) ^ ((4 : ℝ) / 5) ≤ γ₀ * probeLog N := by
    have hroot : 1 / γ₀ ≤ (probeLog N) ^ ((1 : ℝ) / 5) := by
      have hpos5 : 0 ≤ (1 / γ₀) ^ (5 : ℕ) := pow_nonneg hinvγ.le 5
      have hpow := Real.rpow_le_rpow hpos5 hfifth_le (by norm_num : (0 : ℝ) ≤ 1 / 5)
      have hid : ((1 / γ₀) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 1 / γ₀ := by
        rw [← Real.rpow_natCast (1 / γ₀) 5, ← Real.rpow_mul hinvγ.le]
        norm_num
      rw [← hid]
      exact hpow
    have hneg : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ γ₀ := by
      have hpos : 0 < (probeLog N) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (probeLog_pos hNlt) _
      have hinv_le : ((probeLog N) ^ ((1 : ℝ) / 5))⁻¹ ≤ γ₀ := by
        calc ((probeLog N) ^ ((1 : ℝ) / 5))⁻¹ ≤ (1 / γ₀)⁻¹ :=
            (inv_le_inv₀ hpos (div_pos one_pos γ₀_pos)).mpr hroot
          _ = γ₀ := by field_simp
      simpa [Real.rpow_neg (probeLog_pos hNlt).le] using hinv_le
    calc (probeLog N) ^ ((4 : ℝ) / 5)
        = (probeLog N) ^ (-(1 / 5 : ℝ)) * probeLog N := by
          have hsum : (probeLog N) ^ ((4 : ℝ) / 5) =
              (probeLog N) ^ (-(1 / 5 : ℝ) + 1) := by
            congr 1
            ring
          rw [hsum, Real.rpow_add (probeLog_pos hNlt), Real.rpow_one]
      _ ≤ γ₀ * probeLog N :=
          mul_le_mul_of_nonneg_right hneg (probeLog_pos hNlt).le
  have hexp : Real.exp (t / probeH N) ≤ (N : ℝ) ^ γ₀ := by
    have hden : t / probeH N ≤ (probeLog N) ^ ((4 : ℝ) / 5) := by
      have hone : 1 / probeH N = (probeLog N) ^ ((4 : ℝ) / 5) := by
        unfold probeH
        rw [one_div, ← Real.rpow_neg (probeLog_pos hNlt).le]
        congr 1
        ring
      calc t / probeH N ≤ 1 / probeH N :=
          div_le_div_of_nonneg_right ht1 (probeH_pos hNlt).le
        _ = (probeLog N) ^ ((4 : ℝ) / 5) := hone
    rw [← Real.exp_log (Real.rpow_pos_of_pos hNpos _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hNpos]
    calc t / probeH N ≤ (probeLog N) ^ ((4 : ℝ) / 5) := hden
      _ ≤ γ₀ * probeLog N := hinv
  have hrho : bulkRho N γ₀ t =
      (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) * Real.exp (t / probeH N) := by
    rw [bulkRho]
  have hbound : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ t ≤
      C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ₀) := by
    rw [hrho]
    have hnn : 0 ≤ C1 * probeLog N := mul_nonneg hC1 (probeLog_pos hNlt).le
    have hsqrt_mul : Real.sqrt (probeH N) * Real.exp (t / probeH N) ≤
        (N : ℝ) ^ γ₀ := by
      calc Real.sqrt (probeH N) * Real.exp (t / probeH N)
          ≤ 1 * Real.exp (t / probeH N) :=
            mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
        _ = Real.exp (t / probeH N) := by ring
        _ ≤ (N : ℝ) ^ γ₀ := hexp
    calc C1 * probeLog N * Real.sqrt (probeH N) *
          ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) * Real.exp (t / probeH N))
        = C1 * probeLog N * (Real.sqrt (probeH N) * Real.exp (t / probeH N)) *
            (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) := by ring
      _ ≤ C1 * probeLog N * (N : ℝ) ^ γ₀ * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
          exact mul_le_mul_of_nonneg_left hsqrt_mul hnn
      _ = C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ₀) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
          congr 1
          ring_nf
  refine hbound.trans ?_
  calc C1 * probeLog N * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ₀)
      ≤ (N : ℝ) ^ ((1 / 6 : ℝ) - 2 * γ₀) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ₀) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring_nf

/-! ### Nonexceptional particles stay within `b₀` -/

/-- If the heaviest edge at `j` has weight at most `N^{β₀}`, the strong-impulse term in
`(eq:shift)` vanishes, and the position error is the Gronwall factor. -/
theorem fan_nonexceptional_position
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω}
    {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    {A₀ C1 s' : ℝ} {G : SimpleGraph (Fin N)}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β₀)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β₀) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hA₀ : 0 < A₀)
    (kmax : Fin N → Fin N) (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j))
    (hG : ∀ j l : Fin N, G.Adj j l → P.N ^ β₀ < bulkWeight P B.T A₀ j l)
    (j : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s')
    (hW : bulkWeight P B.T A₀ j (kmax j) ≤ (N : ℝ) ^ β₀)
    (hInner : (1 + B.L0 * Real.exp B.L0) * C1 * probeLog N * Real.sqrt (probeH N) *
        probeH N * bulkRho N γ₀ t ≤ inner (N : ℝ)) :
    ‖P.x j t - S.Y j t ω‖ ≤ inner (N : ℝ) := by
  have hPN : P.N = (N : ℝ) := (isPhysical_facts hP).2.2.2.2.1
  have hle := bulk_shift_estimate_indicator (β := β₀) (γ := γ₀) (A₀ := A₀)
    (C1 := C1) (G := G) (s' := s') hP hN3 hs'0 hs's hcomp hC1 hrem hsmall hSupport
    hSep0 β₀_pos hA₀ kmax hk_ne hk_max hG j t ht
  have hnot : ¬ P.N ^ β₀ < bulkWeight P B.T A₀ j (kmax j) := by
    rw [hPN]
    exact not_lt.mpr hW
  rw [ite_eq_right hnot, mul_zero, add_zero] at hle
  refine hle.trans ?_
  simpa [mul_assoc] using hInner

/-- For large `N`, the remainder smallness and the Gronwall factor in
`fan_nonexceptional_position` hold on every physical interval `[0, s] ⊆ [0, 1]`. -/
theorem eventually_fan_nonexceptional_position
    (C1 : ℝ) (hC1 : 0 ≤ C1) (B : VlasovBackground) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
      N0 ≤ N →
      IsPhysicalSystem B S ω s P →
      ∀ {A₀ s' : ℝ} {G : SimpleGraph (Fin N)},
        0 ≤ s' → s' ≤ s →
        (∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β₀) →
        (∀ (i : Fin N) (A : Finset (Fin N)),
          IsBulkAdmissible G (bulkK0 β₀) i A →
          ∀ t : ℝ, 0 ≤ t → t ≤ s' →
            ‖bulkRemainderIntegral B P i A t‖ ≤
              C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ t) →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j →
          (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        0 < A₀ →
        ∀ (kmax : Fin N → Fin N), (∀ j, kmax j ≠ j) →
          (∀ j l, l ≠ j →
            bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j)) →
          (∀ j l : Fin N, G.Adj j l → P.N ^ β₀ < bulkWeight P B.T A₀ j l) →
          ∀ j t, t ∈ Icc (0 : ℝ) s' →
            bulkWeight P B.T A₀ j (kmax j) ≤ (N : ℝ) ^ β₀ →
            ‖P.x j t - S.Y j t ω‖ ≤ inner (N : ℝ) := by
  obtain ⟨Nsmall, hNsmall, hsmall⟩ := eventually_fan_bulk_small C1 hC1
  obtain ⟨Nshift, hNshift, hshift⟩ :=
    eventually_fan_shift_le_inner C1 B.L0 hC1 B.hL0
  refine ⟨max Nsmall Nshift, le_trans hNsmall (le_max_left _ _), ?_⟩
  intro N Ω _ S ω s P hN hP A₀ s' G hs'0 hs's hcomp hrem hSupport hSep0 hA₀
    kmax hk_ne hk_max hG j t ht hW
  have hNs : Nsmall ≤ N := le_trans (le_max_left _ _) hN
  have hNh : Nshift ≤ N := le_trans (le_max_right _ _) hN
  have hs1 : s' ≤ 1 := hs's.trans ((isPhysical_facts hP).2.1.trans B.hT_le_one)
  exact fan_nonexceptional_position hP (le_trans hNsmall hNs) hs'0 hs's hcomp hC1 hrem
    (hsmall N hNs s' hs'0 hs1) hSupport hSep0 hA₀ kmax hk_ne hk_max hG j t ht hW
    (hshift N hNh t ht.1 (ht.2.trans hs1))

/-- Position and velocity replacement of a label with no strong neighbors. The
velocity control follows from the full exterior remainder and the field Lipschitz
bound, so it does not require differentiating the position approximation. -/
theorem fan_nonexceptional_velocity
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω}
    {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) {b₀ t : ℝ} (ht : t ∈ Icc 0 s) (hb₀ : 0 ≤ b₀)
    (hx : ∀ u ∈ Icc 0 t, ‖P.x i u - S.Y i u ω‖ ≤ b₀)
    (hrem : ‖bulkRemainderIntegral B P i ∅ t‖ ≤ b₀) :
    ‖P.v i t - S.U i t ω‖ ≤ (1 + B.L0) * b₀ := by
  have htT : t ≤ B.T := ht.2.trans hP.2.1
  have hbound : ‖∫ u in (0 : ℝ)..t, (B.E u (P.x i u) - B.E u (S.Y i u ω))‖ ≤
      B.L0 * b₀ := by
    calc
      _ ≤ (B.L0 * b₀) * |t - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        have hu' := uIoc_subset_uIcc hu
        rw [uIcc_of_le ht.1] at hu'
        exact (B.hE_lip u ⟨hu'.1, hu'.2.trans htT⟩ _ _).trans
          (mul_le_mul_of_nonneg_left (hx u hu') B.hL0)
      _ ≤ _ := by
        rw [sub_zero, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (mul_nonneg B.hL0 hb₀) (htT.trans B.hT_le_one)
  rw [physical_v_sub_background_eq hP i ∅ (by simp) ht.1 ht.2]
  simp only [Finset.sum_empty, intervalIntegral.integral_zero, add_zero]
  exact (norm_add_le _ _).trans (by linarith)

/-- The bulk exterior remainder fits inside the inner scale of the fan net,
uniformly over time. -/
theorem eventually_fan_remainder_le_inner (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc (0 : ℝ) 1,
      C * probeLog N * Real.sqrt (probeH N) * bulkRho N γ₀ t ≤ inner N := by
  have hγ : 0 < γ₀ / 2 := half_pos γ₀_pos
  obtain ⟨L₀, hlog⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop hγ).bound (c := (C + 1)⁻¹) (by positivity))
  let H₀ := Real.exp ((2 / γ₀) ^ (5 : ℕ))
  refine ⟨max 3 ⌈max L₀ H₀⌉₊, le_max_left _ _, ?_⟩
  intro N hN t ht
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 1 ≤ probeLog N := (one_lt_log_of_three_le (by exact_mod_cast hN3)).le
  have hbdd : max L₀ H₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_max_right 3 _) hN)
  have hlarge : (2 / γ₀) ^ (5 : ℕ) ≤ probeLog N :=
    (Real.le_log_iff_exp_le hNpos).mpr ((le_max_right _ _).trans hbdd)
  have hgpos := γ₀_pos
  have hdec : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ γ₀ / 2 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 / γ₀) ^ (5 : ℕ))
      hlarge (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    have heq : ((2 / γ₀) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) = γ₀ / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 / γ₀), Nat.cast_ofNat,
        show (5 : ℝ) * (-(1 / 5 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [γ₀_pos.ne']
    rwa [heq] at h
  have hh0 : 0 < probeH N := probeH_pos (by omega)
  have hpow : (probeH N)⁻¹ ≤ (γ₀ / 2) * probeLog N := by
    rw [probeH, ← Real.rpow_neg (by linarith : 0 ≤ probeLog N),
      show - (-(4 / 5 : ℝ)) = -(1 / 5 : ℝ) + 1 by ring,
      Real.rpow_add (by linarith : 0 < probeLog N), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hdec (by linarith)
  have hexp : Real.exp (t / probeH N) ≤ (N : ℝ) ^ (γ₀ / 2) := by
    rw [Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
    change t / probeH N ≤ probeLog N * (γ₀ / 2)
    calc
      _ ≤ 1 / probeH N := div_le_div_of_nonneg_right ht.2 hh0.le
      _ ≤ _ := by simpa only [one_div, mul_comm] using hpow
  have hcoef : C * probeLog N ≤ (N : ℝ) ^ (γ₀ / 2) := by
    have h := hlog (N : ℝ) ((le_max_left _ _).trans hbdd)
    change |probeLog N| ≤ (C + 1)⁻¹ * |(N : ℝ) ^ (γ₀ / 2)| at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
      ← div_eq_inv_mul] at h
    have h' := (le_div_iff₀ (by positivity : 0 < C + 1)).mp h
    nlinarith only [h', hL]
  have hsqrt : Real.sqrt (probeH N) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  have hstep : C * probeLog N * Real.sqrt (probeH N) ≤ (N : ℝ) ^ (γ₀ / 2) := by
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ C * probeLog N) hsqrt).trans hcoef
  have hsplit : (N : ℝ) ^ γ₀ = (N : ℝ) ^ (γ₀ / 2) * (N : ℝ) ^ (γ₀ / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [bulkRho, fan_inner_factor hNpos, hsplit]
  calc
    _ = ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ₀)) *
        (C * probeLog N * Real.sqrt (probeH N) * Real.exp (t / probeH N)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hstep hexp (Real.exp_pos _).le (Real.rpow_nonneg hNpos.le _)) (by positivity)



end
end CoulombR12.Fan
