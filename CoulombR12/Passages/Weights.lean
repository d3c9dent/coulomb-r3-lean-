import CoulombR12.Passages.Singular
import CoulombR12.Passages.Initial

/-! The actual normalized time measure including initial, averaged and
singular terms. The secondary error carries its own coefficient. -/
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


/-- The two tail contributions with quadratic decay, and the entire
averaged contribution, assembled for the physical time measure. -/
theorem weightMeasure_tail {T Tbar A₀ M : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hM : 1 ≤ M) :
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M * F.h < |t - F.tau|} ≤
      (((Cinit / K + Csing) * (M ^ 2)⁻¹) +
        (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) *
          P.totalWeight i j T A₀ + (A₀ * Real.log P.N)⁻¹ * (F.firstError + F.remote) := by
  dsimp only
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
  let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
  let E : Set ℝ := {t | M * F.h < |t - F.tau|}
  let S := (A₀ * Real.log P.N)⁻¹
  let W := P.totalWeight i j T A₀
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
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
        (Csing * (M ^ 2)⁻¹) * W + S * F.remote := by
    refine (mul_le_mul_of_nonneg_left (F.singular_strict_tail_relative hM) hS.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    exact le_trans (le_of_eq (show S * (Csing * (M ^ 2)⁻¹ * P.W_int i j (Icc 0 P.t₁)) =
      (Csing * (M ^ 2)⁻¹) * (S * P.W_int i j (Icc 0 P.t₁)) by ring))
      (mul_le_mul_of_nonneg_left hW' (by dsimp [Csing]; positivity))
  let b := P.pulseInitialWindow i j Tbar
  have h0 : (0 : ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl, F.htau.1.trans F.htau.2⟩
  have hr0 := F.hsep 0 h0
  have hb : 0 < b := lt_min hTbar (div_pos hr0 (P.qScale_pos_of_r_pos hr0))
  have hinit : S * (F.initialWeight / b * volume.real (E ∩ Icc (-b) 0)) ≤
      (Cinit / K * (M ^ 2)⁻¹) * W + S * F.firstError := by
    refine (mul_le_mul_of_nonneg_left (F.initial_strict_tail hTbar hM) hS.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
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
      (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)) * W + S * (F.firstError + F.remote)
  rw [Measure.real, GroupSystem.pulseWeightMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hS.le, ← Measure.real, pulseTimeMeasure_real_apply hE
      (fun t ht => P.pulseWeightDensity_nonneg i j ht F.hsep hT hN3)
      (P.pulseWeightDensity_continuousOn i j F.h0 F.hsim F.hsep T), hsplit]
  change S * (max (F.initialWeight / b) 0 * _ + _) ≤ _
  rw [max_eq_left (div_nonneg F.initialWeight_nonneg hb.le)]
  linarith only [hadv, hinit, hsing]

/-- Uniform upper bound for the full pulse weight. The radius bound is used
only for the averaged impulse term. -/
theorem totalWeight_upper {T A₀ R : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) (hR : F.p ≤ R) :
    P.totalWeight i j T A₀ ≤
      ((F.Cq / F.c) ^ 2 + (2 / T) * F.K₂ * R +
        F.qFactor * F.K₃ * (2 + Real.log F.Cq) ^ 2) *
          (Real.log P.N / A₀) * F.Wscale := by
  have hL := log_pos_of_three_le hN3
  have hL1 := one_lt_log_of_three_le hN3
  have hp := F.p_pos
  have hQ := F.hQ
  have hc := F.hc
  have h₂ := F.pos₂
  have h₃ := F.pos₃
  have hW := F.Wscale_pos
  have hq := F.qFactor_pos
  have hTc : (blockLen T P.N)⁻¹ ≤ 2 * Real.log P.N / T := by
    rw [blockLen, inv_div]
    apply div_le_div_of_nonneg_right _ hT.le
    exact (Nat.ceil_lt_add_one hL.le).le.trans (by linarith)
  have hL2 : 1 ≤ Real.log P.N ^ 2 := one_le_pow₀ hL1.le
  have hLL : Real.log P.N ≤ Real.log P.N ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL1.le hL.le]
  have hR' : F.p * F.Q ≤ R := (mul_le_of_le_one_right hp.le F.hQ1).trans hR
  have hR0 := hp.le.trans hR
  have hI1 : P.I_int i j (Icc 0 P.t₁) ≤ F.K₂ * R * F.Wscale := by
    exact F.impulse_upper.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR' (by positivity)) hW.le)
  have hI2 : (blockLen T P.N)⁻¹ * P.I_int i j (Icc 0 P.t₁) ≤
      (2 / T) * F.K₂ * R * F.Wscale * Real.log P.N ^ 2 := by
    calc
      _ ≤ (2 * Real.log P.N / T) * (F.K₂ * R * F.Wscale) :=
        mul_le_mul hTc hI1 (P.I_int_nonneg i j _) (by positivity)
      _ = (2 / T) * F.K₂ * R * F.Wscale * Real.log P.N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)
  have hW2 : P.W_int i j (Icc 0 P.t₁) ≤
      F.qFactor * F.K₃ * (2 + Real.log F.Cq) ^ 2 * F.Wscale * Real.log P.N ^ 2 :=
    (F.W_int_upper.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (F.logFactor_upper hN3) (by positivity)) hW.le)).trans_eq (by ring)
  have hinit : F.initialWeight ≤ (F.Cq / F.c) ^ 2 * F.Wscale * Real.log P.N ^ 2 :=
    F.initialWeight_upper.trans (le_mul_of_one_le_right (by positivity) hL2)
  rw [P.pulseWeight_total_formula i j F.h0 F.hsim F.hsep hT hN3 hsT]
  calc
    _ ≤ (A₀ * Real.log P.N)⁻¹ *
        ((((F.Cq / F.c) ^ 2 + (2 / T) * F.K₂ * R +
        F.qFactor * F.K₃ * (2 + Real.log F.Cq) ^ 2) * F.Wscale) * Real.log P.N ^ 2) :=
      mul_le_mul_of_nonneg_left (by change F.initialWeight + _ + _ ≤ _; linarith only [hinit, hI2, hW2])
        (by positivity)
    _ = _ := by field_simp

end Profile
end Passages
end
end CoulombR12
