import CoulombR12.Passages.Physical

/-! Compare the singular tail with the physical W mass plus the
secondary height. No logarithmic loss is charged to the main tail. -/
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

/-- The strict tail on the physical prefix is empty for short prefixes. On
long prefixes its singular mass is controlled by the central mass. -/
theorem singular_strict_tail_relative {M : ℝ} (hM : 1 ≤ M) :
    (∫ t in ({t | M * F.h < |t - F.tau|} ∩ Ioc 0 P.t₁), F.singularDensity t) ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)) *
        (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁) + F.remote := by
  let E := {t | M * F.h < |t - F.tau|} ∩ Ioc 0 P.t₁
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hh := F.h_pos
  have hC := F.hC
  have hc := F.hc
  have hq := F.qFactor_pos
  have hK : 0 < (8 * F.C ^ 3) * F.qFactor := by positivity
  by_cases hs : F.h ≤ P.t₁
  · let E' := Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}
    have hEs : E ⊆ E' := fun t ht => ⟨Ioc_subset_Icc_self ht.2, le_of_lt (show M * F.h < |t - F.tau| from ht.1)⟩
    have hE' : MeasurableSet E' := measurableSet_Icc.inter
      (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
    have hE's : E' ⊆ Icc 0 P.t₁ := inter_subset_left
    have hb := setIntegral_mono_set (F.singular_integrable.mono_set hE's)
      ((ae_restrict_mem hE').mono fun t ht => F.singular_density_nonneg t (hE's ht))
      hEs.eventuallySubset
    have hpow : ((1 + M) ^ 2)⁻¹ ≤ (M ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hM0) (pow_le_pow_left₀ hM0.le (by linarith) 2)
    have hL := F.logFactor_pos
    have hA := F.Wscale_pos
    have hw : F.logFactor * F.Wscale ≤ ((8 * F.C ^ 3) * F.qFactor) *
        P.W_int i j (Icc 0 P.t₁) := by
      have h := F.W_int_lower_of_width hs
      rwa [mul_assoc, inv_mul_eq_div, div_le_iff₀ hK, mul_comm (P.W_int i j _)] at h
    refine (hb.trans (F.singular_tail hM0.le)).trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * (M ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (F.qFactor * (F.c ^ 3)⁻¹ * (M ^ 2)⁻¹) * (F.logFactor * F.Wscale) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  · have he : E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := ht.2
      have ha := F.htau.1
      have hb := F.htau.2
      have htime : |t - F.tau| ≤ P.t₁ := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hwidth : F.h ≤ M * F.h := by
        simpa using mul_le_mul_of_nonneg_right hM hh.le
      exact hs (hwidth.trans (ht.1.le.trans htime))
    change (∫ t in E, F.singularDensity t) ≤ _
    rw [he, setIntegral_empty]
    refine add_nonneg ?_ F.remote_nn
    exact mul_nonneg (by positivity) (by
      rw [← F.singular_int_eq]
      exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg))
theorem logFactor_upper (hN3 : 3 ≤ P.N) :
    F.logFactor ≤ (2 + Real.log F.Cq) ^ 2 * Real.log P.N ^ 2 := by
  have hN := P.hN
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hlogCq := Real.log_nonneg F.hCq
  have hL := one_lt_log_of_three_le hN3
  have hN1 : 1 ≤ P.N := by linarith
  have hNinv : P.N⁻¹ ≤ 1 := (inv_le_one₀ hN).2 hN1
  have hr := F.hsep F.tau F.htau
  have hqt : P.N⁻¹ ≤ P.qScale i j F.tau := by
    unfold GroupSystem.qScale
    apply le_min hNinv
    have hi : 0 ≤ (Real.sqrt (P.N * P.r i j F.tau))⁻¹ := by positivity
    by_cases h : P.N⁻¹ ≤ P.r i j F.tau
    · linarith only [h, hi, norm_nonneg (P.vRel i j F.tau)]
    · have hm : P.N * P.r i j F.tau ≤ 1 := by
        simpa only [mul_inv_cancel₀ hN.ne'] using
          mul_le_mul_of_nonneg_left (le_of_not_ge h) hN.le
      have hs : Real.sqrt (P.N * P.r i j F.tau) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hm
      have hs' : 1 ≤ (Real.sqrt (P.N * P.r i j F.tau))⁻¹ :=
        (one_le_inv₀ (Real.sqrt_pos.2 (mul_pos hN hr))).2 hs
      linarith only [hNinv, hs', hr, norm_nonneg (P.vRel i j F.tau)]
  have hl := Real.log_le_log (inv_pos.mpr hN) (hqt.trans (F.hq F.tau F.htau).2)
  rw [Real.log_inv, Real.log_mul hCq.ne' F.hQ.ne'] at hl
  have hlog := Real.log_nonpos F.hQ.le F.hQ1
  unfold logFactor
  rw [abs_of_nonpos hlog, ← mul_pow]
  apply pow_le_pow_left₀ (by linarith) _ 2
  nlinarith only [hl, hL, mul_nonneg hlogCq (sub_nonneg.mpr hL.le)]

end Profile
end Passages
end
end CoulombR12
