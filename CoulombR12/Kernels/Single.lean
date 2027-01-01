import CoulombR12.Kernels.Local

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

lemma unitBallVolumeR3_pos : 0 < unitBallVolumeR3 :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).ne'
    measure_ball_lt_top.ne

lemma volume_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolumeR3 * r ^ 3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h := volume_real_closedBall_R3 x hr
  rw [measureReal_def] at h
  rw [h, mul_comm]

lemma sFinite_phaseDensity (g : PhasePoint → ℝ) : SFinite (phaseDensity g) := by
  unfold phaseDensity; infer_instance


/-- Mass bound for the integrand `H_t` of `\cW_{p,q}(X, Y)` at time `t ∈ [-Tbar, T]`:
`E_Y[H_t] ≤ B.Cf * unitBallVolumeR3² * C3⁶ * q²`. -/
lemma WIntegrand_mass_le {t : ℝ} (ht : t ∈ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) := by
  let h : PhasePoint → ℝ≥0∞ := fun w =>
    if ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q then
      ENNReal.ofReal ((p ^ 3 * q)⁻¹)
    else 0
  have hh_meas : Measurable h := by
    have hset : MeasurableSet {w : PhasePoint | ‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q} :=
      (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
        (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  change ∫⁻ z : PhasePoint, h (B.Ψ 0 t z) ∂(phaseDensity (B.f 0)) ≤ _
  rw [← lintegral_map hh_meas (B.hΨ_meas 0 t), B.hΨ_transport t ht]
  unfold phaseDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (B.hfExt_meas t).ennreal_ofReal hh_meas]
  have hCf_le : ∫⁻ w : PhasePoint, ENNReal.ofReal (B.fExt t w) * h w ≤
      ENNReal.ofReal B.Cf * ∫⁻ w : PhasePoint, h w := by
    rw [← lintegral_const_mul _ hh_meas]
    exact lintegral_mono fun w => by gcongr; exact B.hfExt_bound t ht w
  refine hCf_le.trans ?_
  have hprod : ∫⁻ w : PhasePoint, h w =
      ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
        (volume (Metric.closedBall (Xpos t) (C3 * p)) *
          volume (Metric.closedBall (Xvel t) (C3 * q))) := by
    let S : Set PhasePoint :=
      Metric.closedBall (Xpos t) (C3 * p) ×ˢ Metric.closedBall (Xvel t) (C3 * q)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
    have heq : h = S.indicator (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹)) := by
      ext w
      by_cases hw : w ∈ S
      · have h1 : ‖Xpos t - w.1‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
        have h2 : ‖Xvel t - w.2‖ ≤ C3 * q := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        simp [h, Set.indicator_of_mem hw, h1, h2]
      · have hnot : ¬ (‖Xpos t - w.1‖ ≤ C3 * p ∧ ‖Xvel t - w.2‖ ≤ C3 * q) := by
          intro ⟨h1, h2⟩
          apply hw
          exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1,
                 by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h2⟩
        simp [h, Set.indicator_of_notMem hw, hnot]
    rw [heq, lintegral_indicator hS_meas, setLIntegral_const,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hprod, volume_closedBall_R3 (Xpos t) (by positivity), volume_closedBall_R3 (Xvel t) (by positivity)]
  rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul B.hCf.le]
  apply le_of_eq; congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]

/-- Two-time density bound for `H_t` against any measurable `h : R3 → ℝ≥0∞` evaluated at `Y(t')`. -/
lemma WIntegrand_two_time_le {t t' : ℝ}
    (ht : t ∈ Icc (-B.Tbar) B.T) (ht' : t' ∈ Icc (-B.Tbar) B.T) (hne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    (Xpos Xvel : ℝ → R3) {h : R3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
          h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * |t - t'| ^ 3)) *
        ∫⁻ y : R3, h y := by
  let g : R3 × R3 → ℝ≥0∞ := fun xy =>
    (if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * h xy.2
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun xy : R3 × R3 =>
        if ‖Xpos t - xy.1‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) :=
      measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    exact h1.mul (hh.comp measurable_snd)
  have hle : ∫⁻ z : PhasePoint,
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t *
        h (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g ((B.Ψ 0 t z).1, (B.Ψ 0 t' z).1) ∂(phaseDensity (B.f 0)) := by
    refine lintegral_mono fun z => ?_
    dsimp only [g, WIntegrand]
    gcongr
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact zero_le
    · exact le_rfl
  refine hle.trans ((B.two_time_lintegral_le ht ht' hne short hg_meas).trans ?_)
  have hint_g : ∫⁻ x : R3, ∫⁻ y : R3, g (x, y) =
      ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q) * ∫⁻ y : R3, h y := by
    have h1 : ∀ x : R3, ∫⁻ y : R3, g (x, y) =
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * ∫⁻ y : R3, h y :=
      fun x => by
        dsimp only [g]
        exact lintegral_const_mul' (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) h
          (by split_ifs <;> simp)
    simp_rw [h1]
    have hball : ∀ x : R3,
        (if ‖Xpos t - x‖ ≤ C3 * p then ENNReal.ofReal ((p ^ 3 * q)⁻¹) else 0) * (∫⁻ y : R3, h y) =
        (Metric.closedBall (Xpos t) (C3 * p)).indicator
          (fun _ => ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ y : R3, h y) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (Xpos t) (C3 * p)
      · have : ‖Xpos t - x‖ ≤ C3 * p := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        simp [Set.indicator_of_mem hx, this]
      · have : ¬ ‖Xpos t - x‖ ≤ C3 * p := by
          intro h1; apply hx; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [Set.indicator_of_notMem hx, this]
    simp_rw [hball]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      volume_closedBall_R3 (Xpos t) (by positivity), mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_mul (by have := B.hCf; positivity)]
  apply le_of_eq; congr 2
  have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp [ne_of_gt hq, ne_of_gt hd_pos]

/-- Characteristics starting in `support (B.f 0)` are `(B.C0 + B.Emax)`-Lipschitz on `[-Tbar, T]`. -/
lemma flow_pos_lipschitz_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-B.Tbar) B.T) (hs₂ : s₂ ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1‖ ≤ (B.C0 + B.Emax) * |s₁ - s₂| := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hv0 : ‖z.2‖ ≤ B.C0 := by linarith [norm_nonneg z.1]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hvel_bound : ∀ u ∈ Icc (-B.Tbar) B.T, ‖(B.Ψ 0 u z).2‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hode : (B.Ψ 0 u z).2 - z.2 = ∫ r in (0 : ℝ)..u, B.EExt r (B.Ψ 0 r z).1 := by
      simpa only [EExt] using B.hΨ_ode_vel 0 h0_mem u hu z
    have hE_le : ∀ r ∈ uIoc (0 : ℝ) u, ‖B.EExt r (B.Ψ 0 r z).1‖ ≤ B.Emax := by
      intro r hr
      have hr_mem : r ∈ Icc (-B.Tbar) B.T := uIcc_subset_Icc h0_mem hu (uIoc_subset_uIcc hr)
      unfold EExt
      split_ifs with hneg
      · rw [norm_zero]; exact B.hEmax
      · exact B.hE_bound r ⟨le_of_not_gt hneg, hr_mem.2⟩ _
    have hint_le : ‖(B.Ψ 0 u z).2 - z.2‖ ≤ B.Emax * |u - 0| := by
      rw [hode]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hE_le
    have habs_le : |u - 0| ≤ 1 := by
      rw [sub_zero, abs_le]
      exact ⟨by linarith [hu.1, B.hTbar_le, B.hT_le_one], hu.2.trans B.hT_le_one⟩
    have htri : ‖(B.Ψ 0 u z).2‖ ≤ ‖z.2‖ + ‖(B.Ψ 0 u z).2 - z.2‖ := by
      have h := norm_add_le z.2 ((B.Ψ 0 u z).2 - z.2)
      have heq : z.2 + ((B.Ψ 0 u z).2 - z.2) = (B.Ψ 0 u z).2 := by abel
      rwa [heq] at h
    nlinarith [B.hEmax]
  have hsub1 : (B.Ψ 0 s₁ z).1 - z.1 = ∫ u in (0 : ℝ)..s₁, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₁ hs₁ z
  have hsub2 : (B.Ψ 0 s₂ z).1 - z.1 = ∫ u in (0 : ℝ)..s₂, (B.Ψ 0 u z).2 :=
    B.hΨ_ode_pos 0 h0_mem s₂ hs₂ z
  have hint1 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₁ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₁)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u => (B.Ψ 0 u z).2) volume 0 s₂ :=
    ((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc h0_mem hs₂)).intervalIntegrable
  have hdiff : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 = ∫ u in s₂..s₁, (B.Ψ 0 u z).2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint2
      (((B.hΨ_cont_vel 0 h0_mem z).mono (uIcc_subset_Icc hs₂ hs₁)).intervalIntegrable)
    have h2 : (B.Ψ 0 s₁ z).1 - (B.Ψ 0 s₂ z).1 =
        ((B.Ψ 0 s₁ z).1 - z.1) - ((B.Ψ 0 s₂ z).1 - z.1) := by abel
    rw [h2, hsub1, hsub2, ← h1]
    abel
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
    hvel_bound u (uIcc_subset_Icc hs₂ hs₁ (uIoc_subset_uIcc hu))

/-- **Lemma `l:two` (`eq:Wone`)**: `E_Y[W_{p,q}(X, Y)] ≤ C * q² * volume J`. -/
theorem lemma_2_2_Wone {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by
  have hmeas_joint : Measurable (fun p' : PhasePoint × ℝ =>
      WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s p'.1).1) (fun s => (B.Ψ 0 s p'.1).2) p'.2) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (B.Ψ 0 p'.2 p'.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (B.Ψ 0 p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (B.Ψ 0 p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have : SFinite (phaseDensity (B.f 0)) := sFinite_phaseDensity (B.f 0)
  unfold WTest
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
          ∂(phaseDensity (B.f 0))
      ≤ ∫⁻ _ in J, ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) :=
        setLIntegral_mono' hJ_meas fun t ht =>
          B.WIntegrand_mass_le (hJ_sub ht) hC3 hp hq Xpos Xvel
    _ = ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by simp


end IntervalBackground
end
end CoulombR12
