import CoulombR12.Passages.Weights

/-! The singular part of the main-cell tail has no contribution from a secondary encounter. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages CoulombR3.Section2.Background
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} (F : Profile P i j)
    {T Tbar A₀ M : ℝ} {E : Set ℝ}

def ringSet (M : ℝ) := {t | M * F.h < |t - F.tau|} ∩ {t | |t - F.tau| ≤ F.lag/4}

theorem measurable (M : ℝ) : MeasurableSet (ringSet F M) :=
  (measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable).inter
    (measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const)

theorem cubic (mn : 0 ≤ M) :
    (∫ t in ringSet F M ∩ Ioc 0 P.t₁, (P.N*P.r i j t^3)⁻¹) ≤
      (F.c ^ 3)⁻¹ * F.Dscale * ((1 + M) ^ 2)⁻¹ := by
  let I := Icc (0:ℝ) P.t₁ ∩ {t | |t-F.tau| ≤ F.lag}
  let J := {t : ℝ | M*F.h ≤ |t-F.tau|}
  have m : MeasurableSet I := measurableSet_Icc.inter
    (measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const)
  have b : MeasurableSet J :=
    measurableSet_le measurable_const (continuous_id'.sub continuous_const).abs.measurable
  have e : I ∩ J ⊆ Icc 0 P.t₁ := inter_subset_left.trans inter_subset_left
  have u : ringSet F M ∩ Ioc 0 P.t₁ ⊆ I ∩ J := by
    intro t h
    have x : |t-F.tau| ≤ F.lag/4 := h.1.2
    exact ⟨⟨Ioc_subset_Icc_self h.2,by change |t-F.tau| ≤ F.lag; linarith [F.law.lp]⟩,
      le_of_lt (show M * F.h < |t-F.tau| from h.1.1)⟩
  apply (setIntegral_mono_set (F.cubic_integrable.mono_set e)
    ((ae_restrict_mem (m.inter b)).mono fun t z => F.cubic_nonneg t (e z)) u.eventuallySubset).trans
  refine ((F.law.compare F.htau F.p_pos F.hc m inter_subset_left
    (fun t z => F.near _ z.1 z.2)).2.2 _ (mul_nonneg mn F.h_pos.le)).trans_eq ?_
  have qp := F.hQ
  rw [Profile.h,show F.p + F.Q*(M*(F.p/F.Q)) = F.p*(1+M) by field_simp]
  simp only [Profile.Dscale,mul_pow,mul_inv]
  ring

theorem singular (hM : 1 ≤ M) :
    (∫ t in ringSet F M ∩ Ioc 0 P.t₁, F.singularDensity t) ≤
      (F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)) *
        (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁) := by
  have hM0 := zero_lt_one.trans_le hM
  have hh := F.h_pos
  have hC := F.hC
  have hc := F.hc
  have hq := F.qFactor_pos
  have hK : 0 < (8 * F.C ^ 3) * F.qFactor := by positivity
  by_cases hs : F.h ≤ P.t₁
  · have u := (F.singular_compare_on _ ((measurable F M).inter measurableSet_Ioc)
      (inter_subset_right.trans Ioc_subset_Icc_self)).2
    have hpow : ((1 + M) ^ 2)⁻¹ ≤ (M ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hM0) (pow_le_pow_left₀ hM0.le (by linarith) 2)
    have hL := F.logFactor_pos
    have hA := F.Wscale_pos
    have hw : F.logFactor * F.Wscale ≤ ((8 * F.C ^ 3) * F.qFactor) *
        P.W_int i j (Icc 0 P.t₁) := by
      have h := F.W_int_lower_of_width hs
      rwa [mul_assoc, inv_mul_eq_div, div_le_iff₀ hK, mul_comm (P.W_int i j _)] at h
    refine (u.trans (mul_le_mul_of_nonneg_left (cubic F hM0.le) (by positivity [F.hQ]))).trans ?_
    rw [F.Dscale_eq]
    calc
      _ = (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * ((1+M)^2)⁻¹ := by
        have := F.hQ; field_simp
      _ ≤ (F.qFactor * (F.c ^ 3)⁻¹ * F.logFactor * F.Wscale) * (M ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (F.qFactor * (F.c ^ 3)⁻¹ * (M ^ 2)⁻¹) * (F.logFactor * F.Wscale) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)
  · have he : ringSet F M ∩ Ioc 0 P.t₁ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := ht.2
      have ha := F.htau.1
      have hb := F.htau.2
      have htime : |t - F.tau| ≤ P.t₁ := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hwidth : F.h ≤ M * F.h := by
        simpa using mul_le_mul_of_nonneg_right hM hh.le
      exact hs (hwidth.trans ((le_of_lt (show M * F.h < |t-F.tau| from ht.1.1)).trans htime))
    rw [he, setIntegral_empty]
    exact mul_nonneg (by positivity) (by
      rw [← F.singular_int_eq]
      exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg))


end
end CoulombR12.Outer
