import CoulombR12.Outer.Central

/-! Recompute the measure bound on the main cell. The initial window only meets this set when the minimizer lies in the first cell. -/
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

theorem main_tail {T Tbar A₀ M : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hM : 1 ≤ M) :
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    (P.pulseWeightMeasure i j T Tbar A₀).real (ringSet F M) ≤
      (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
        (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) *
          P.totalWeight i j T A₀ := by
  dsimp only
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
  let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
  let E : Set ℝ := (ringSet F M)
  let S := (A₀ * Real.log P.N)⁻¹
  let W := P.totalWeight i j T A₀
  have hE : MeasurableSet E :=
    measurable F M
  have hU : E ∩ Ioc 0 P.t₁ ⊆ Icc 0 P.t₁ := inter_subset_right.trans Ioc_subset_Icc_self
  have hp := F.p_pos
  have hQ := F.hQ
  have hc := F.hc
  have hC := F.hC
  have h₂ := F.pos₂
  have hq := F.qFactor_pos
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN := P.hN
  have hL1 := one_lt_log_of_three_le hN3
  have hL := log_pos_of_three_le hN3
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hS : 0 < S := by dsimp [S]; positivity
  have hW : S * (K * F.Wscale) ≤ W := F.totalWeight_lower hT hA₀ hN3 hsT
  have hWS : S * F.Wscale ≤ W / K := by
    apply (le_div_iff₀ hK).2
    convert hW using 1
    ring
  have hTc : (blockLen T P.N)⁻¹ ≤ 2 * Real.log P.N / T := by
    rw [blockLen, inv_div]
    apply div_le_div_of_nonneg_right _ hT.le
    have hceil := Nat.ceil_lt_add_one hL.le
    exact hceil.le.trans (by linarith)
  have hbase : ContinuousOn (fun t => (P.N * P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (F.r_cont.pow 2)).inv₀
      (fun t ht => (mul_pos hN (pow_pos (F.hsep t ht) _)).ne')
  have hbase' : IntegrableOn (fun t => (P.N * P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    hbase.integrableOn_compact isCompact_Icc
  have hI : (∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) ≤
      P.I_int i j (Icc 0 P.t₁) := by
    have hb := setIntegral_mono_set hbase'
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by positivity [F.hsep t ht])
      hU.eventuallySubset
    simpa only [GroupSystem.I_int, mul_inv, integral_const_mul] using hb
  have hIpos := P.I_int_nonneg i j (Icc 0 P.t₁)
  have hI' := hI.trans F.impulse_upper
  have hlen := blockLen_pos hT hN3
  have hadv :
      S * ((blockLen T P.N)⁻¹ * ∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) ≤
        ((2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) * W := by
    have hcoeff : 0 ≤ (2 * Real.log P.N / T) * (F.K₂ * (F.p * F.Q)) := by positivity
    calc
      _ ≤ S * ((blockLen T P.N)⁻¹ * (F.K₂ * (F.p * F.Q) * F.Wscale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI' (inv_nonneg.mpr hlen.le)) hS.le
      _ ≤ S * ((2 * Real.log P.N / T) * (F.K₂ * (F.p * F.Q) * F.Wscale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTc
          (by positivity [F.Wscale_pos])) hS.le
      _ = _ * (S * F.Wscale) := by
        show _ = ((2 * Real.log P.N / T) * (F.K₂ * (F.p * F.Q))) * _
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWS hcoeff).trans_eq (by ring)
  have hwpos : 0 ≤ P.W_int i j (Icc 0 P.t₁) := by
    rw [← F.singular_int_eq]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mono F.singular_density_nonneg)
  have hW' : S * P.W_int i j (Icc 0 P.t₁) ≤ W := by
    dsimp [W]
    rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg F.initialWeight_nonneg (mul_nonneg (inv_nonneg.mpr hlen.le) hIpos))) hS.le
  have hsing :
      S * (∫ t in E ∩ Ioc 0 P.t₁, F.singularDensity t) ≤
        (Csing * (M ^ 2)⁻¹) * W := by
    refine (mul_le_mul_of_nonneg_left (singular F hM) hS.le).trans ?_
    exact le_trans (le_of_eq (show S * (Csing * (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁)) =
      (Csing * (M ^ 2)⁻¹) * (S * P.W_int i j (Icc 0 P.t₁)) by ring))
      (mul_le_mul_of_nonneg_left hW' (by dsimp [Csing]; positivity))
  let b := P.pulseInitialWindow i j Tbar
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hr0 := F.hsep 0 h0
  have hb : 0 < b := lt_min hTbar (div_pos hr0 (P.qScale_pos_of_r_pos hr0))
  have hinit : S * (F.initialWeight / b * volume.real (E ∩ Icc (-b) 0)) ≤
      (Cinit / K * (M ^ 2)⁻¹) * W := by
    have init : F.initialWeight / b * volume.real (E ∩ Icc (-b) 0) ≤
        Cinit * (M ^ 2)⁻¹ * F.Wscale := by
      by_cases l : F.tau ≤ F.lag
      · have m : E ∩ Icc (-b) 0 ⊆ {t | M * F.h < |t-F.tau|} ∩ Icc (-b) 0 :=
          fun _ h => ⟨h.1.1,h.2⟩
        exact (mul_le_mul_of_nonneg_left (measureReal_mono m
          (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top)))
            (div_nonneg F.initialWeight_nonneg hb.le)).trans (F.initial_local_tail l hTbar hM)
      have empty : E ∩ Icc (-b) 0 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t z
        have a : |t-F.tau| ≤ F.lag/4 := z.1.2
        exact l (by linarith [z.2.2,neg_le_abs (t-F.tau),F.law.lp])
      rw [empty,measureReal_empty,mul_zero]
      dsimp [Cinit]
      positivity [F.Wscale_pos]
    refine (mul_le_mul_of_nonneg_left init hS.le).trans ?_
    calc
      _ = (Cinit * (M ^ 2)⁻¹) * (S * F.Wscale) := by dsimp [Cinit]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWS (by dsimp [Cinit]; positivity)).trans_eq (by ring)
  have hsplit :
      (∫ t in E ∩ Ioc 0 P.t₁, P.pulseWeightDensity i j T t) =
        (blockLen T P.N)⁻¹ * (∫ t in E ∩ Ioc 0 P.t₁, (P.N * P.r i j t ^ 2)⁻¹) +
        (∫ t in E ∩ Ioc 0 P.t₁, F.singularDensity t) := by
    have hfun : P.pulseWeightDensity i j T = fun t =>
        (blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ + F.singularDensity t := by
      ext t
      rw [GroupSystem.pulseWeightDensity, F.singular_eq]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hfun, integral_add ((hbase'.mono_set hU).const_mul _)
      (F.singular_integrable.mono_set hU), integral_const_mul]
  change (P.pulseWeightMeasure i j T Tbar A₀).real E ≤
    (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
      (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) * W
  rw [Measure.real, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hS.le, ← Measure.real, pulseTimeMeasure_real_apply hE
      (fun t ht => P.pulseWeightDensity_nonneg i j ht F.hsep hT hN3)
      (P.pulseWeightDensity_continuousOn i j F.h0 F.hsim F.hsep T), hsplit]
  change S * (max (F.initialWeight / b) 0 * _ + _) ≤ _
  rw [max_eq_left (div_nonneg F.initialWeight_nonneg hb.le)]
  linarith only [hadv, hinit, hsing]

end
end CoulombR12.Outer
