import CoulombR12.Kernels.Double

/-! Adapted from ATG CoulombR3.Section2.Kernels. In R12 the field
budget is absent. Every joint observation is in one short interval. -/

open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory ProbabilityTheory Set
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
namespace IntervalBackground
variable (B : IntervalBackground)

/-- Constant for the mixed `B * W` bound in Lemma `l:two`. -/
noncomputable def C_mixed (C3 Rmax : ℝ) : ℝ :=
  Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) * (1 + Rmax) ^ 2

/-- **Lemma `l:two` (mixed bound)**:
`E_Y[B_λ(X, Y) * W_{p',q'}(Y, Z)] ≤ C_mixed * B_1(X, Z)`. -/
theorem lemma_2_2_mixed {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b lam p' q' Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hRmax : 0 ≤ Rmax)
    {Xpos Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let Wf : PhasePoint → ℝ≥0∞ := fun z =>
    WTest J C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
  let Bf : PhasePoint → ℝ≥0∞ := fun z =>
    BTest J b lam (fun s => (B.Ψ 0 s z).1) Xpos
  have hWf_meas : Measurable Wf := by
    have hH_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s p0.1).1) (fun s => (B.Ψ 0 s p0.1).2) p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      have hset : MeasurableSet {p0 : PhasePoint × ℝ |
          ‖Zpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p' ∧ ‖Zvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q'} :=
        (measurableSet_le ((hZpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
          (measurableSet_le ((hZvel.comp measurable_snd).sub hvel_m).norm measurable_const)
      exact measurable_const.ite hset measurable_const
    exact hH_joint.lintegral_prod_right'
  have hBf_meas : Measurable Bf := by
    have hG_joint : Measurable (fun p0 : PhasePoint × ℝ =>
        BIntegrand lam (fun s => (B.Ψ 0 s p0.1).1) Xpos p0.2) := by
      have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.add (hpos_m.sub (hXpos.comp measurable_snd)).norm).pow_const 2).inv)
    exact measurable_const.mul hG_joint.lintegral_prod_right'
  -- Symmetry: `B(X, Y) * W(Y, Z) = Bf z * Wf z`.
  have hsym : ∀ z : PhasePoint,
      BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
        WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
      (Bf z * (Wf z) ^ (1 / 2 : ℝ)) * (Wf z) ^ (1 / 2 : ℝ) := fun z => by
    rw [BTest_comm, WTest_comm, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num; rfl
  simp_rw [hsym]
  -- Cauchy-Schwarz in `z`.
  have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ0 hpq
    (f := fun z => Bf z * (Wf z) ^ (1 / 2 : ℝ))
    (g := fun z => (Wf z) ^ (1 / 2 : ℝ))
    (hBf_meas.mul (hWf_meas.pow_const (1 / 2 : ℝ))).aemeasurable
    (hWf_meas.pow_const (1 / 2 : ℝ)).aemeasurable
  have hL1 : ∀ z, (Bf z * (Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z * (Bf z) ^ 2 := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num; rw [mul_comm]
  have hL2 : ∀ z, ((Wf z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = Wf z := fun z => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hL1, hL2] at hCS
  have hWB2 := B.lemma_2_2_WB2 hJ_meas hJ_sub localJ hC3 hb hlam hp' hq' hZpos hZvel hXpos
  have hW1 := B.lemma_2_2_Wone hJ_meas hJ_sub hC3 hp' hq' hZpos hZvel
  have hprod_le :
      (∫⁻ z : PhasePoint, Wf z * (Bf z) ^ 2 ∂μ0) ^ (1 / 2 : ℝ) *
        (∫⁻ z : PhasePoint, Wf z ∂μ0) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
        volume J := by
    have h1 := ENNReal.rpow_le_rpow hWB2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_le_rpow hW1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (mul_le_mul' h1 h2).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hvol : (volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ) = volume J := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    calc (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ) *
            (volume J) ^ (1 / 2 : ℝ))
        = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            ((volume J) ^ (1 / 2 : ℝ) * (volume J) ^ (1 / 2 : ℝ)) := by ring
      _ = (ENNReal.ofReal (B.C_WB2 C3 / b ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ^ (1 / 2 : ℝ)) *
            volume J := by rw [hvol]
      _ ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
            volume J := by
          gcongr
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (B.C_WB2_nonneg hC3) (by positivity)) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by have := B.hCf; have := unitBallVolumeR3_pos; positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by have := B.C_WB2_nonneg hC3; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (div_nonneg (B.C_WB2_nonneg hC3) (by positivity))]
          have hq'2 : q' ^ 2 ≤ 1 := by nlinarith
          have hle_in : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) ≤
              B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 := by
            have hnn : 0 ≤ B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2 :=
              div_nonneg (mul_nonneg (B.C_WB2_nonneg hC3)
                (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)) (by positivity)
            have heq : B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) * q' ^ 2 := by ring
            rw [heq]; nlinarith
          calc Real.sqrt (B.C_WB2 C3 / b ^ 2 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2))
              ≤ Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) / b ^ 2) :=
                Real.sqrt_le_sqrt hle_in
            _ = Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b := by
                rw [Real.sqrt_div (mul_nonneg (B.C_WB2_nonneg hC3)
                  (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)),
                  Real.sqrt_sq hb.le]
  -- Lower bound `BTest J b 1 Xpos Zpos` by `(1 / (b * (1 + Rmax)²)) * volume J`.
  have hB1_lb : volume J ≤
      ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t := by
    calc volume J
        = ∫⁻ _ in J, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ t in J, ENNReal.ofReal ((1 + Rmax) ^ 2) * BIntegrand 1 Xpos Zpos t := by
          refine setLIntegral_mono' hJ_meas fun t htJ => ?_
          dsimp only [BIntegrand]
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 + ‖Xpos t - Zpos t‖) ^ 2 ≤ (1 + Rmax) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hXZ_bdd t htJ]) 2
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          exact h1
      _ = ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hXpos.sub hZpos).norm).pow_const 2).inv))
  refine hCS.trans (hprod_le.trans ?_)
  unfold BTest C_mixed
  calc ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          volume J
      ≤ ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
          (ENNReal.ofReal ((1 + Rmax) ^ 2) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
          (1 + Rmax) ^ 2) *
          (ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t) := by
        have hconst :
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) / b) *
              ENNReal.ofReal ((1 + Rmax) ^ 2) =
            ENNReal.ofReal (Real.sqrt (B.C_WB2 C3 * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)) *
              (1 + Rmax) ^ 2) * ENNReal.ofReal (1 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [← mul_assoc, hconst, mul_assoc]


end IntervalBackground
end
end CoulombR12
