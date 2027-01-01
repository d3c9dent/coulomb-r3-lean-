import CoulombR12.Passages.Physical

/-! The special contribution at launch. If the central date is remote
from zero the pair of dates (0,τ) controls the whole initial mass. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j)


/-- Initial contribution to the unnormalized weight. -/
noncomputable def initialWeight (_ : Profile P i j) : ℝ :=
  (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹

theorem initialWeight_nonneg : 0 ≤ F.initialWeight := by
  unfold initialWeight
  positivity [P.hN]

theorem initialWeight_decay (l : F.tau ≤ F.lag) :
    F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale * ((1 + F.tau / F.h) ^ 2)⁻¹ := by
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hp := F.p_pos
  have hQ := F.hQ
  have hh := F.h_pos
  have hc := F.hc
  have hK : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hr : F.c * (F.p + F.Q * F.tau) ≤ P.r i j 0 := by
    simpa only [Profile.p, zero_sub, abs_neg, abs_of_nonneg ha] using F.near 0 h0 (by rw [zero_sub, abs_neg, abs_of_nonneg ha]; exact l)
  have hq := (F.hq 0 h0).1
  have H : P.N * (F.c * (F.p + F.Q * F.tau)) ^ 2 * (F.Q / F.Cq) ^ 2 ≤
      P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hN.le)
      (pow_le_pow_left₀ (by positivity) hq 2) (by positivity) (by positivity)
  have he : F.p + F.Q * F.tau = F.p * (1 + F.tau / F.h) := by
    unfold Profile.h
    field_simp
  refine (inv_anti₀ (by positivity) H).trans_eq ?_
  unfold Wscale pulseAmp
  rw [he]
  field_simp

theorem initialWeight_lower_of_short (hs : P.t₁ ≤ F.h) :
    (4 * F.C ^ 2 * F.Cq ^ 2)⁻¹ * F.Wscale ≤ F.initialWeight := by
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hp := F.p_pos
  have hQ := F.hQ
  have hC := F.hC
  have hN := P.hN
  have hK : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * F.tau) := by
    simpa only [Profile.p, zero_sub, abs_neg, abs_of_nonneg ha] using (show P.r i j 0 ≤ F.C * (F.p + F.Q * |0-F.tau|) from F.upper 0 h0)
  have hh : F.Q * F.h = F.p := by unfold Profile.h; field_simp
  have hstep := mul_le_mul_of_nonneg_left (F.htau.2.trans hs) hQ.le
  have hR : P.r i j 0 ≤ 2 * F.C * F.p := by
    rw [hh] at hstep
    linarith only [hr, mul_le_mul_of_nonneg_left hstep hC.le]
  have H : P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2 ≤
      P.N * (2 * F.C * F.p) ^ 2 * (F.Cq * F.Q) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep 0 h0).le hR 2) hN.le)
      (pow_le_pow_left₀ hq0.le (F.hq 0 h0).2 2) (by positivity) (by positivity)
  refine (inv_anti₀ (by positivity [F.hsep 0 h0]) H).trans_eq' ?_
  unfold Wscale pulseAmp
  field_simp
  ring

theorem initial_at (h0 : (0:ℝ) ∈ Icc 0 P.t₁) :
    F.initialWeight ≤ F.Cq ^ 2 * height P.N F.Q (P.r i j) 0 / F.Q := by
  have q := F.hQ
  have a := F.hsep 0 h0
  have n := P.hN
  have b : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  refine (inv_anti₀ (by positivity : 0 < P.N * P.r i j 0 ^ 2 * (F.Q/F.Cq) ^ 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (F.hq 0 h0).1 2)
      (by positivity : 0 ≤ P.N * P.r i j 0 ^ 2))).trans_eq ?_
  unfold height
  field_simp

theorem initialWeight_upper :
    F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale := by
  have h0 : (0:ℝ) ∈ Icc 0 P.t₁ := left_mem_Icc.mpr F.law.time
  have c := F.hc
  have q := F.hQ
  have l : F.Cq ≤ F.Cq / F.c :=
    (le_div_iff₀ c).mpr (mul_le_of_le_one_right (by linarith [F.hCq]) F.law.cu)
  have u := (F.initial_at h0).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (F.law.maximum h0) (sq_nonneg _)) q.le)
  rw [← F.peak_eq,F.Dscale_eq] at u
  refine u.trans ?_
  rw [← mul_assoc, mul_assoc (F.Cq ^ 2),mul_div_assoc, mul_div_cancel_left₀ _ q.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [F.hCq]) l 2) F.Wscale_pos.le

theorem logFactor_lower : 1 ≤ F.logFactor :=
  one_le_pow₀ (by linarith [abs_nonneg (Real.log F.Q)])

/-- A lower bound for the total weight that works on both short and long
prefixes. The short case uses the initial term. -/
theorem totalWeight_lower {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) :
    (A₀ * Real.log P.N)⁻¹ *
      (min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹) * F.Wscale)
        ≤ P.totalWeight i j T A₀ := by
  have hL := log_pos_of_three_le hN3
  have hfactor : 0 ≤ (A₀ * Real.log P.N)⁻¹ := by positivity
  have hI : 0 ≤ (blockLen T P.N)⁻¹ * P.I_int i j (Icc 0 P.t₁) :=
    mul_nonneg (inv_nonneg.mpr (blockLen_pos hT hN3).le) (P.I_int_nonneg i j _)
  have hW : 0 ≤ P.W_int i j (Icc 0 P.t₁) := by
    rw [← F.singular_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg)
  rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
  apply mul_le_mul_of_nonneg_left _ hfactor
  change _ ≤ F.initialWeight + _ + _
  by_cases hs : F.h ≤ P.t₁
  · have hA : 0 ≤ ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.Wscale :=
      mul_nonneg (by positivity [F.hC, F.qFactor_pos]) F.Wscale_pos.le
    have h := mul_le_mul_of_nonneg_right F.logFactor_lower hA
    have hh : ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.Wscale ≤ P.W_int i j (Icc 0 P.t₁) :=
      (by simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
        h.trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using F.W_int_lower_of_width hs))
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) F.Wscale_pos.le).trans
      (hh.trans (le_add_of_nonneg_left (add_nonneg F.initialWeight_nonneg hI)))
  · exact ((mul_le_mul_of_nonneg_right (min_le_left ..) F.Wscale_pos.le).trans
      (F.initialWeight_lower_of_short (le_of_not_ge hs))).trans
      (le_add_of_nonneg_right hI |>.trans (le_add_of_nonneg_right hW))

/-- A tail meeting the initial interval requires the initial phase to lie
far from the pulse centre, so its entire initial mass is already small. -/
theorem initial_local_tail (l : F.tau ≤ F.lag) {Tbar M : ℝ} (hTbar : 0 < Tbar) (hM : 1 ≤ M) :
    F.initialWeight / P.pulseInitialWindow i j Tbar *
      volume.real ({t | M * F.h < |t - F.tau|} ∩ Icc (-P.pulseInitialWindow i j Tbar) 0) ≤
      ((F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2) * (M ^ 2)⁻¹ * F.Wscale := by
  let b := P.pulseInitialWindow i j Tbar
  let E := {t | M * F.h < |t - F.tau|} ∩ Icc (-b) 0
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  have hb : 0 < b := lt_min hTbar (div_pos (F.hsep 0 h0) hq0)
  have hC := F.hC
  have hc := F.hc
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hW := F.Wscale_pos
  have hh := F.h_pos
  have hM0 := zero_lt_one.trans_le hM
  have hD : 0 < 1 + F.tau / F.h := by positivity
  by_cases hE : E.Nonempty
  · obtain ⟨t, ht⟩ := hE
    have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * F.tau) := by
      simpa only [Profile.p, zero_sub, abs_neg, abs_of_nonneg ha] using (show P.r i j 0 ≤ F.C * (F.p + F.Q * |0-F.tau|) from F.upper 0 h0)
    have hq := (F.hq 0 h0).1
    have hQ := F.hQ
    have hp := F.p_pos
    have hbc : b ≤ F.C * F.Cq * (F.h + F.tau) := by
      refine (min_le_right ..).trans ((div_le_div₀ (by positivity : 0 ≤ F.C * (F.p + F.Q * F.tau)) hr (div_pos hQ hCq) hq).trans_eq ?_)
      unfold Profile.h
      field_simp
    have ht' : M * F.h ≤ F.tau + b := by
      have hlt : M * F.h < |t - F.tau| := ht.1
      rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.2.trans ha))] at hlt
      linarith only [hlt, ht.2.1]
    have hMp : M ≤ (1 + F.C * F.Cq) * (1 + F.tau / F.h) := by
      apply (le_div_iff₀ hh).2 ht' |>.trans
      apply (div_le_iff₀ hh).2
      have he : (1 + F.tau / F.h) * F.h = F.h + F.tau := by
        rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
      rw [mul_assoc, he]
      nlinarith only [hbc, hh.le]
    have hMp' := pow_le_pow_left₀ hM0.le hMp 2
    rw [mul_pow] at hMp'
    have hdec : ((1 + F.tau / F.h) ^ 2)⁻¹ ≤
        (1 + F.C * F.Cq) ^ 2 * (M ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hM0), one_mul]
      exact hMp'
    have hv : volume.real E ≤ b := by
      have he : volume (Icc (-b) 0) = ENNReal.ofReal b := by
        rw [Real.volume_Icc, sub_neg_eq_add, zero_add]
      have hne : volume (Icc (-b) 0) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
      exact (ENNReal.toReal_mono hne (measure_mono inter_subset_right)).trans_eq
        (he ▸ ENNReal.toReal_ofReal hb.le)
    change F.initialWeight / b * volume.real E ≤ _
    calc
      _ ≤ F.initialWeight / b * b :=
        mul_le_mul_of_nonneg_left hv (div_nonneg F.initialWeight_nonneg hb.le)
      _ = F.initialWeight := div_mul_cancel₀ _ hb.ne'
      _ ≤ _ := ((F.initialWeight_decay l).trans (mul_le_mul_of_nonneg_left hdec
        (by positivity))).trans_eq (by ring)
  · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    change F.initialWeight / b * volume.real E ≤ _
    rw [he, measureReal_empty, mul_zero]
    positivity

def firstError := F.Cq ^ 2 * F.ss / F.Q
theorem firstError_nn : 0 ≤ F.firstError := by
  unfold firstError
  positivity [F.hss,F.hQ]

theorem initial_strict_tail {Tbar M : ℝ} (hTbar : 0 < Tbar) (hM : 1 ≤ M) :
    F.initialWeight / P.pulseInitialWindow i j Tbar *
      volume.real ({t | M * F.h < |t - F.tau|} ∩ Icc (-P.pulseInitialWindow i j Tbar) 0) ≤
      ((F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2) * (M ^ 2)⁻¹ * F.Wscale + F.firstError := by
  let b := P.pulseInitialWindow i j Tbar
  let E := {t | M * F.h < |t - F.tau|} ∩ Icc (-b) 0
  have ha := F.htau.1
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, ha.trans F.htau.2⟩
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  have hb : 0 < b := lt_min hTbar (div_pos (F.hsep 0 h0) hq0)
  by_cases l : F.tau ≤ F.lag
  · exact (F.initial_local_tail l hTbar hM).trans (le_add_of_nonneg_right F.firstError_nn)
  have j : F.lag ≤ |0-F.tau| := by
    rw [zero_sub,abs_neg,abs_of_nonneg ha]; exact le_of_not_ge l
  have v : volume.real E ≤ b := by
    refine (measureReal_mono inter_subset_right isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc,sub_neg_eq_add,zero_add,max_eq_left hb.le]
  have r := F.law.away h0 j
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity [F.Wscale_pos]))
  calc
    _ ≤ F.initialWeight / b * b := mul_le_mul_of_nonneg_left v
      (div_nonneg F.initialWeight_nonneg hb.le)
    _ = F.initialWeight := div_mul_cancel₀ _ hb.ne'
    _ ≤ _ := (F.initial_at h0).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left r (sq_nonneg _)) F.hQ.le)

end Profile
end Passages
end
end CoulombR12
