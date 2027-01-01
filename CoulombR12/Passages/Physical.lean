import CoulombR12.Passages.Profile

/-! Physical masses. The central lower estimate uses only the global
speed upper bound. The upper estimate uses all the cells. Adapted
from ATG Section2.PulseMass, now allowing multiple encounters. -/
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

/-- If the positive-time prefix is at least one width, its central window
already carries a fixed fraction of the singular mass scale. -/
theorem D_int_lower_of_width (hs : F.h ≤ P.t₁) :
    (8 * F.C ^ 3)⁻¹ * F.Dscale ≤ P.D_int i j (Icc 0 P.t₁) := by
  have hp := F.p_pos
  have hQ := F.hQ
  have hC := F.hC
  have hN := P.hN
  have h := pulse_central_mass F.h_pos F.htau hs F.cubic_integrable F.cubic_nonneg
    (K := (P.N * (2 * F.C * F.p) ^ 3)⁻¹) (fun t ht hdist => by
      have he : F.Q * F.h = F.p := by unfold Profile.h; field_simp
      have hmul := mul_le_mul_of_nonneg_left hdist hQ.le
      have hr : P.r i j t ≤ F.C * (F.p + F.Q * |t - F.tau|) := F.upper t ht
      have hr' : P.r i j t ≤ 2 * F.C * F.p := by
        linarith only [hr, mul_le_mul_of_nonneg_left hmul hC.le, congrArg (F.C * ·) he]
      exact inv_anti₀ (mul_pos hN (pow_pos (F.hsep t ht) 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep t ht).le hr' 3) hN.le))
  rw [F.D_int_eq]
  refine h.trans_eq' ?_
  unfold Profile.h Dscale
  field_simp
  ring

/-- The actual singular measure has total mass comparable to `Q A_e`,
including prefixes shorter than one width. -/
theorem DStar_mass {Tbar : ℝ} (hTbar : 0 < Tbar) :
    min ((8 * F.C ^ 3)⁻¹) ((4 * F.C ^ 2 * F.Cq)⁻¹) * F.Dscale ≤
        (P.pulseDStarMeasure i j Tbar).real univ ∧
      (P.pulseDStarMeasure i j Tbar).real univ ≤
        ((F.c ^ 2)⁻¹ * F.Cq + F.K₃) * F.Dscale := by
  have hp := F.p_pos
  have hc := F.hc
  have hC := F.hC
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hs : 0 ≤ P.t₁ := F.htau.1.trans F.htau.2
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, hs⟩
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 h0)
  let init := (P.N * P.r i j 0 ^ 2 * P.qScale i j 0)⁻¹
  rw [P.pulseDStarMeasure_real_univ i j F.h0 F.hsep hTbar]
  change _ ≤ init + _ ∧ init + _ ≤ _
  have hinit : 0 ≤ init := by dsimp [init]; positivity
  have hD : 0 ≤ P.D_int i j (Icc 0 P.t₁) := by
    rw [F.D_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.cubic_nonneg)
  have hinit_upper : init ≤ (F.c ^ 2)⁻¹ * F.Cq * F.Dscale := by
    have hr : F.c * F.p ≤ P.r i j 0 :=
      (mul_le_of_le_one_left hp.le F.law.cu).trans (F.minimum 0 h0)
    have H :
        P.N * (F.c * F.p) ^ 2 * (F.Q / F.Cq) ≤ P.N * P.r i j 0 ^ 2 * P.qScale i j 0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hN.le)
        (F.hq 0 h0).1 (by positivity) (by positivity)
    refine (inv_anti₀ (by positivity) H).trans_eq ?_
    unfold Dscale
    field_simp
  refine ⟨?_, (add_le_add hinit_upper F.D_int_upper).trans_eq (by ring)⟩
  by_cases hh : F.h ≤ P.t₁
  · exact ((mul_le_mul_of_nonneg_right (min_le_left ..) F.Dscale_pos.le).trans
        (F.D_int_lower_of_width hh)).trans (le_add_of_nonneg_left hinit)
  · have hτ : F.tau ≤ F.h := F.htau.2.trans (le_of_not_ge hh)
    have he : F.Q * F.h = F.p := by unfold Profile.h; field_simp
    have hτ' : F.Q * F.tau ≤ F.p := he ▸ mul_le_mul_of_nonneg_left hτ hQ.le
    have hr : P.r i j 0 ≤ F.C * (F.p + F.Q * |0 - F.tau|) := F.upper 0 h0
    rw [zero_sub, abs_neg, abs_of_nonneg F.htau.1] at hr
    have hr' : P.r i j 0 ≤ 2 * F.C * F.p := by
      linarith only [hr, mul_le_mul_of_nonneg_left hτ' hC.le]
    have H :
        P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ≤ P.N * (2 * F.C * F.p) ^ 2 * (F.Cq * F.Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.hsep 0 h0).le hr' 2) hN.le)
        (F.hq 0 h0).2 hq0.le (by positivity)
    have hlow : (4 * F.C ^ 2 * F.Cq)⁻¹ * F.Dscale ≤ init := by
      have hr0 := F.hsep 0 h0
      refine (inv_anti₀ (by positivity) H).trans_eq' ?_
      unfold Dscale
      field_simp; ring
    exact ((mul_le_mul_of_nonneg_right (min_le_right ..) F.Dscale_pos.le).trans hlow).trans
      (le_add_of_nonneg_right hD)


private theorem pulse_log_ratio_le {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K)
    (hxy : x ≤ K * y) (hyx : y ≤ K * x) :
    (1 + |Real.log x|) ^ 2 / x ≤
      (K * (1 + Real.log K) ^ 2) * ((1 + |Real.log y|) ^ 2 / y) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hlogK := Real.log_nonneg hK
  have hxy' := Real.log_le_log hx hxy
  have hyx' := Real.log_le_log hy hyx
  rw [Real.log_mul hK0.ne' hy.ne'] at hxy'
  rw [Real.log_mul hK0.ne' hx.ne'] at hyx'
  have hab : |Real.log x - Real.log y| ≤ Real.log K := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum := abs_add_le (Real.log x - Real.log y) (Real.log y)
  rw [sub_add_cancel] at hsum
  have h : 1 + |Real.log x| ≤ (1 + Real.log K) * (1 + |Real.log y|) := by
    linarith only [hab, hsum, mul_nonneg hlogK (abs_nonneg (Real.log y))]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |Real.log x|) h 2
  have hden : x⁻¹ ≤ K * y⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hy).2
    have hh := mul_le_mul_of_nonneg_right hyx (inv_nonneg.mpr hx.le)
    rwa [mul_assoc, mul_inv_cancel₀ hx.ne', mul_one, mul_comm y] at hh
  calc
    _ = (1 + |Real.log x|) ^ 2 * x⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((1 + Real.log K) * (1 + |Real.log y|)) ^ 2 * (K * y⁻¹) :=
      mul_le_mul hsq hden (inv_nonneg.mpr hx.le) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

/-- The positive-time singular component of the unnormalized weight. -/
noncomputable def singularDensity (_ : Profile P i j) (t : ℝ) : ℝ :=
  P.N⁻¹ * ((1 + |Real.log (P.qScale i j t)|) ^ 2 /
    (P.r i j t ^ 3 * P.qScale i j t))

theorem singular_eq (t : ℝ) :
    F.singularDensity t =
      ((1 + |Real.log (P.qScale i j t)|) ^ 2 / P.qScale i j t) *
        (P.N * P.r i j t ^ 3)⁻¹ := by
  simp only [singularDensity, div_eq_mul_inv, mul_inv]
  ring

theorem singular_cont : ContinuousOn F.singularDensity (Icc 0 P.t₁) :=
  continuousOn_const.mul (P.continuousOn_W_integrand F.h0 F.hsim F.hsep)

theorem singular_integrable : IntegrableOn F.singularDensity (Icc 0 P.t₁) :=
  F.singular_cont.integrableOn_compact isCompact_Icc

theorem singular_int_eq {J : Set ℝ} :
    (∫ t in J, F.singularDensity t) = P.W_int i j J := by
  unfold singularDensity GroupSystem.W_int
  rw [integral_const_mul]

theorem qFactor_pos : 0 < F.qFactor := by
  have h := zero_lt_one.trans_le F.hCq
  have hl := Real.log_nonneg F.hCq
  unfold qFactor
  positivity

theorem logFactor_pos : 0 < F.logFactor := by
  unfold logFactor
  positivity

theorem singular_density_compare (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    (F.logFactor / F.Q / F.qFactor) * (P.N * P.r i j t ^ 3)⁻¹ ≤ F.singularDensity t ∧
      F.singularDensity t ≤ (F.qFactor * (F.logFactor / F.Q)) * (P.N * P.r i j t ^ 3)⁻¹ := by
  have hq := P.qScale_pos_of_r_pos (F.hsep t ht)
  have hK := zero_lt_one.trans_le F.hCq
  have hQ := F.hQ
  have hq' := F.hq t ht
  have hlo := (div_le_iff₀ hK).mp hq'.1
  rw [mul_comm] at hlo
  have hh := pulse_log_ratio_le hq hQ F.hCq hq'.2 hlo
  have hl := pulse_log_ratio_le hQ hq F.hCq hlo hq'.2
  rw [F.singular_eq]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (F.cubic_nonneg t ht),
    mul_le_mul_of_nonneg_right hh (F.cubic_nonneg t ht)⟩
  apply (div_le_iff₀ F.qFactor_pos).2
  exact hl.trans_eq (mul_comm _ _)

theorem singular_density_nonneg (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 ≤ F.singularDensity t :=
  (mul_nonneg (by positivity [F.logFactor_pos, F.hQ, F.qFactor_pos]) (F.cubic_nonneg t ht)).trans
    (F.singular_density_compare t ht).1

theorem singular_compare_on (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ Icc 0 P.t₁) :
    (F.logFactor / F.Q / F.qFactor) * (∫ t in E, (P.N * P.r i j t ^ 3)⁻¹) ≤
        ∫ t in E, F.singularDensity t ∧
      (∫ t in E, F.singularDensity t) ≤
        (F.qFactor * (F.logFactor / F.Q)) * ∫ t in E, (P.N * P.r i j t ^ 3)⁻¹ := by
  have hc := F.cubic_integrable.mono_set hsub
  have hw := F.singular_integrable.mono_set hsub
  constructor
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hc.const_mul _) hw hE
      fun t ht => (F.singular_density_compare t (hsub ht)).1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hw (hc.const_mul _) hE
      fun t ht => (F.singular_density_compare t (hsub ht)).2

theorem W_int_upper :
    P.W_int i j (Icc 0 P.t₁) ≤ F.qFactor * F.K₃ * F.logFactor * F.Wscale := by
  rw [← F.singular_int_eq]
  have h := (F.singular_compare_on _ measurableSet_Icc Subset.rfl).2
  rw [← F.D_int_eq] at h
  refine (h.trans (mul_le_mul_of_nonneg_left F.D_int_upper
    (by positivity [F.qFactor_pos, F.logFactor_pos, F.hQ]))).trans_eq ?_
  rw [F.Dscale_eq]
  have hQ := F.hQ.ne'
  field_simp

theorem W_int_lower_of_width (hs : F.h ≤ P.t₁) :
    ((8 * F.C ^ 3) * F.qFactor)⁻¹ * F.logFactor * F.Wscale ≤ P.W_int i j (Icc 0 P.t₁) := by
  rw [← F.singular_int_eq]
  have h := (F.singular_compare_on _ measurableSet_Icc Subset.rfl).1
  rw [← F.D_int_eq] at h
  refine ((mul_le_mul_of_nonneg_left (F.D_int_lower_of_width hs)
    (by positivity [F.logFactor_pos, F.hQ, F.qFactor_pos])).trans h).trans_eq' ?_
  rw [F.Dscale_eq]
  have hQ := F.hQ.ne'
  field_simp

def remote := (F.qFactor * (F.logFactor / F.Q)) * (F.K₃ * F.ss)
lemma remote_nn : 0 ≤ F.remote := by
  unfold remote
  positivity [F.qFactor_pos,F.logFactor_pos,F.hQ,F.pos₃,F.hss]

theorem singular_tail {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in (Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}), F.singularDensity t) ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * ((1 + M) ^ 2)⁻¹ + F.remote := by
  let E := Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}
  have hE : MeasurableSet E := measurableSet_Icc.inter
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
  have h := (F.singular_compare_on E hE inter_subset_left).2
  refine (h.trans (mul_le_mul_of_nonneg_left (F.cubic_tail hM)
    (by positivity [F.qFactor_pos, F.logFactor_pos, F.hQ]))).trans_eq ?_
  rw [F.Dscale_eq,mul_add]
  unfold remote
  have hQ := F.hQ.ne'
  field_simp
end Profile
end Passages
end
end CoulombR12
