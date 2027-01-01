import CoulombR12.Kernels.Square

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

/-- Constant for Lemma `l:two` (`eq:WW`). -/
noncomputable def C_WW (C3 L Rmax : ℝ) : ℝ :=
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  64 * M * K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2)

/-- **Lemma `l:two` (`eq:WW`)**: for `l = max (p / q') (p' / q) ≥ b` and `l_* = min 1 l`,
`E_Y[W_{p,q}(X, Y) * W_{p',q'}(Y, Z)] ≤ (C_WW * b / (q * q' * l)) * B_{l_*}(X, Z)`. -/
theorem lemma_2_2_WW {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b p q p' q' L Rmax : ℝ}
    (hC3 : 0 < C3) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hp' : 0 < p') (hq' : 0 < q') (hq'1 : q' ≤ 1)
    (hl_ge : b ≤ max (p / q') (p' / q))
    (_hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * max (p / q') (p' / q))) *
        BTest J b (min 1 (max (p / q') (p' / q))) Xpos Zpos := by
  let μ0 : Measure PhasePoint := phaseDensity (B.f 0)
  have : SFinite μ0 := sFinite_phaseDensity (B.f 0)
  let l : ℝ := max (p / q') (p' / q)
  let lstar : ℝ := min 1 l
  have hl_pos : 0 < l := lt_of_lt_of_le hb hl_ge
  have hlstar_pos : 0 < lstar := lt_min zero_lt_one hl_pos
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t
  let H' : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    WIntegrand C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel t'
  have hH_joint : Measurable (fun p0 : PhasePoint × ℝ => H p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖Xpos p0.2 - (B.Ψ 0 p0.2 p0.1).1‖ ≤ C3 * p ∧ ‖Xvel p0.2 - (B.Ψ 0 p0.2 p0.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hH'_joint : Measurable (fun p0 : PhasePoint × ℝ => H' p0.2 p0.1) := by
    have hpos_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).1) :=
      measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p0 : PhasePoint × ℝ => (B.Ψ 0 p0.2 p0.1).2) :=
      measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p0 : PhasePoint × ℝ |
        ‖(B.Ψ 0 p0.2 p0.1).1 - Zpos p0.2‖ ≤ C3 * p' ∧ ‖(B.Ψ 0 p0.2 p0.1).2 - Zvel p0.2‖ ≤ C3 * q'} :=
      (measurableSet_le (hpos_m.sub (hZpos.comp measurable_snd)).norm measurable_const).inter
        (measurableSet_le (hvel_m.sub (hZvel.comp measurable_snd)).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  -- Swap `∫⁻ z` inside `∫⁻ t in J, ∫⁻ t' in J`.
  have hswap :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
            WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel ∂μ0 =
        ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 := by
    have hH_t : ∀ z, Measurable (fun t => H t z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
    have hH'_t : ∀ z, Measurable (fun t' => H' t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => H' t' z) hH'_joint
    have hH_z : ∀ t, Measurable (H t) := fun t =>
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have h1 : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 p' q' (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel =
        ∫⁻ t in J, ∫⁻ t' in J, H t z * H' t' z := fun z => by
      dsimp only [WTest, H, H']
      rw [← lintegral_mul_const _ (hH_t z)]
      congr 1; ext t
      exact (lintegral_const_mul _ (hH'_t z)).symm
    simp_rw [h1]
    have hinner_m : Measurable (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) := by
      have : (fun p0 : PhasePoint × ℝ => ∫⁻ t' in J, H p0.2 p0.1 * H' t' p0.1) =
          (fun p0 : PhasePoint × ℝ => H p0.2 p0.1 * ∫⁻ t' in J, H' t' p0.1) := by
        ext ⟨z, t⟩
        exact lintegral_const_mul _ (hH'_t z)
      rw [this]
      exact hH_joint.mul (hH'_joint.lintegral_prod_right'.comp measurable_fst)
    rw [lintegral_lintegral_swap (f := fun z t => ∫⁻ t' in J, H t z * H' t' z) hinner_m.aemeasurable]
    congr 1; ext t
    have hprod_m : Measurable (fun p0 : PhasePoint × ℝ => H t p0.1 * H' p0.2 p0.1) :=
      ((hH_z t).comp measurable_fst).mul hH'_joint
    exact lintegral_lintegral_swap (f := fun z t' => H t z * H' t' z) hprod_m.aemeasurable
  rw [hswap]
  let M : ℝ := max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6)
  let K : ℝ := max (2 * C3) (B.C0 + B.Emax + L)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Pointwise bound on `∫⁻ z, H t z * H' t' z ∂μ0` for `t, t' ∈ J, t ≠ t'`.
  have hpair : ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' →
      ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (64 * M / (q * q') * (((l + ‖Xpos t - Zpos t‖ / K) + |t - t'|) ^ 3)⁻¹) := by
    intro t htJ t' ht'J hne
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
    set r : ℝ := ‖Xpos t - Zpos t‖
    set d : ℝ := |t - t'|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hH_z : Measurable (H t) := Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hH'_z : Measurable (H' t') := Measurable.of_uncurry_right (f := fun z t' => H' t' z) hH'_joint
    -- Case 1: `r > K * (l + d)` -> integrand vanishes a.e. under `μ0`.
    by_cases hfar : K * (l + d) < r
    · have hzero : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 = 0 := by
        unfold μ0 phaseDensity
        have hwd := lintegral_withDensity_eq_lintegral_mul volume (B.hf_meas 0).ennreal_ofReal
          (hH_z.mul hH'_z)
        simp only [Pi.mul_apply] at hwd
        rw [hwd]
        refine (lintegral_eq_zero_iff ((B.hf_meas 0).ennreal_ofReal.mul (hH_z.mul hH'_z))).mpr
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hfz : B.f 0 z = 0
        · simp [hfz]
        · by_cases hH1 : ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ C3 * p
          · by_cases hH2 : ‖(B.Ψ 0 t' z).1 - Zpos t'‖ ≤ C3 * p'
            · exfalso
              have hYlip := B.flow_pos_lipschitz_on_support hfz ht ht'
              have hZlip := hZ_lip t htJ t' ht'J
              have htri : r ≤ ‖Xpos t - (B.Ψ 0 t z).1‖ + ‖(B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1‖ +
                  ‖(B.Ψ 0 t' z).1 - Zpos t'‖ + ‖Zpos t' - Zpos t‖ := by
                have heq : Xpos t - Zpos t =
                    (Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                      ((B.Ψ 0 t' z).1 - Zpos t') + (Zpos t' - Zpos t) := by abel
                dsimp only [r]; rw [heq]
                have h1 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1) +
                  ((B.Ψ 0 t' z).1 - Zpos t')) (Zpos t' - Zpos t)
                have h2 := norm_add_le ((Xpos t - (B.Ψ 0 t z).1) + ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1))
                  ((B.Ψ 0 t' z).1 - Zpos t')
                have h3 := norm_add_le (Xpos t - (B.Ψ 0 t z).1) ((B.Ψ 0 t z).1 - (B.Ψ 0 t' z).1)
                linarith
              have hp_le : p ≤ l := le_trans (by rw [le_div_iff₀ hq']; nlinarith) (le_max_left _ _)
              have hp'_le : p' ≤ l := le_trans (by rw [le_div_iff₀ hq]; nlinarith) (le_max_right _ _)
              have hK1 : 2 * C3 ≤ K := le_max_left _ _
              have hK2 : B.C0 + B.Emax + L ≤ K := le_max_right _ _
              have hr_le : r ≤ K * (l + d) := by nlinarith
              linarith
            · have : H' t' z = 0 := by dsimp only [H', WIntegrand]; simp [hH2]
              simp [this]
          · have : H t z = 0 := by dsimp only [H, WIntegrand]; simp [hH1]
            simp [this]
      rw [hzero]; exact zero_le
    -- Case 2: `r ≤ K * (l + d)`. Combine the 3 bounds.
    · push Not at hfar
      -- Bound A: mass at `t` times sup of `H' t'`.
      have hA : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
        have hH'_le : ∀ z, H' t' z ≤ ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := fun z => by
          dsimp only [H', WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH'_le z
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((p' ^ 3 * q')⁻¹) :=
              lintegral_mul_const _ hH_z
          _ ≤ ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((p' ^ 3 * q')⁻¹) := by
              gcongr; exact B.WIntegrand_mass_le ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p' / q) ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (p' ^ 3 * q')⁻¹ =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hp', ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p' / q) ^ 3)⁻¹ = M * (1 / (q * q') * ((p' / q) ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound B: mass at `t'` times sup of `H t`.
      have hB : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
        have hH_le : ∀ z, H t z ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) := fun z => by
          dsimp only [H, WIntegrand]; split_ifs; exact le_rfl; exact zero_le
        have hcomm : ∀ z, H' t' z =
            WIntegrand C3 p' q' Zpos Zvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t' :=
          fun z => WIntegrand_comm C3 p' q' _ _ Zpos Zvel t'
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, ENNReal.ofReal ((p ^ 3 * q)⁻¹) * H' t' z ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hH_le z
          _ = ENNReal.ofReal ((p ^ 3 * q)⁻¹) * ∫⁻ z : PhasePoint, H' t' z ∂μ0 :=
              lintegral_const_mul _ hH'_z
          _ ≤ ENNReal.ofReal ((p ^ 3 * q)⁻¹) *
                ENNReal.ofReal (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) := by
              gcongr; simp_rw [hcomm]; exact B.WIntegrand_mass_le ht' hC3 hp' hq' Zpos Zvel
          _ ≤ ENNReal.ofReal (M / (q * q') * ((p / q') ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have hrew : (p ^ 3 * q)⁻¹ * (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 * q' ^ 2) =
                  (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6) * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by
                field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hq']
              rw [hrew]
              have : M / (q * q') * ((p / q') ^ 3)⁻¹ = M * (1 / (q * q') * ((p / q') ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound C: two-time density bound.
      have hC : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
        let h_ball : R3 → ℝ≥0∞ := fun y =>
          if ‖y - Zpos t'‖ ≤ C3 * p' then ENNReal.ofReal ((p' ^ 3 * q')⁻¹) else 0
        have hh_m : Measurable h_ball :=
          measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
        have hle_ball : ∀ z, H' t' z ≤ h_ball (B.Ψ 0 t' z).1 := fun z => by
          dsimp only [H', WIntegrand, h_ball]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 h1.1)
          · exact zero_le
          · exact le_rfl
        have hint_ball : ∫⁻ y : R3, h_ball y = ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by
          have heq : h_ball =
              (Metric.closedBall (Zpos t') (C3 * p')).indicator (fun _ => ENNReal.ofReal ((p' ^ 3 * q')⁻¹)) := by
            ext y; by_cases hy : y ∈ Metric.closedBall (Zpos t') (C3 * p')
            · have hy' : ‖y - Zpos t'‖ ≤ C3 * p' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_mem hy, hy']
            · have : ¬ ‖y - Zpos t'‖ ≤ C3 * p' := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hy
              simp [h_ball, Set.indicator_of_notMem hy, this]
          rw [heq, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
            volume_closedBall_R3 (Zpos t') (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hp', ne_of_gt hq']
        calc ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * h_ball (B.Ψ 0 t' z).1 ∂μ0 :=
              lintegral_mono fun z => by gcongr; exact hle_ball z
          _ ≤ ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ∫⁻ y : R3, h_ball y :=
              B.WIntegrand_two_time_le ht ht' hne (localJ _ htJ _ ht'J) hC3 hp hq Xpos Xvel hh_m
          _ = ENNReal.ofReal (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3)) *
                ENNReal.ofReal (unitBallVolumeR3 * C3 ^ 3 / q') := by rw [hint_ball]
          _ ≤ ENNReal.ofReal (M / (q * q') * (d ^ 3)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by have := B.hCf; have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM2 : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M :=
                le_max_right _ _
              have hrew : B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 / (q * d ^ 3) *
                    (unitBallVolumeR3 * C3 ^ 3 / q') =
                  (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) *
                    (1 / (q * q') * (d ^ 3)⁻¹) := by
                field_simp [ne_of_gt hq, ne_of_gt hq', ne_of_gt hd_pos]
              rw [hrew]
              have : M / (q * q') * (d ^ 3)⁻¹ = M * (1 / (q * q') * (d ^ 3)⁻¹) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Combine A, B, C: `min ≤ M / (q*q') * (max l d)⁻³ ≤ 64 * M / (q*q') * (l + r/K + d)⁻³`.
      have hmax_le : ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (M / (q * q') * ((max l d) ^ 3)⁻¹) := by
        by_cases h1 : d ≤ l
        · rw [max_eq_left h1]
          by_cases h2 : p' / q ≤ p / q'
          · rw [show l = p / q' from max_eq_left h2]; exact hB
          · rw [show l = p' / q from max_eq_right (le_of_not_ge h2)]; exact hA
        · rw [max_eq_right (le_of_not_ge h1)]; exact hC
      refine hmax_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hld : (l + r / K) + d ≤ 4 * max l d := by
        have hrK : r / K ≤ l + d := (div_le_iff₀ hK_pos).mpr (by linarith)
        have h1 : l ≤ max l d := le_max_left l d
        have h2 : d ≤ max l d := le_max_right l d
        linarith
      have hcub : ((l + r / K) + d) ^ 3 ≤ 64 * (max l d) ^ 3 := by
        have h1 : ((l + r / K) + d) ^ 3 ≤ (4 * max l d) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hld 3
        linarith [show (4 * max l d) ^ 3 = 64 * (max l d) ^ 3 by ring]
      have hinv : ((max l d) ^ 3)⁻¹ ≤ 64 * (((l + r / K) + d) ^ 3)⁻¹ := by
        have hpos1 : 0 < (max l d) ^ 3 := by positivity
        have hpos2 : 0 < ((l + r / K) + d) ^ 3 := by positivity
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have h1 : 1 = ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ :=
          (mul_inv_cancel₀ hpos2.ne').symm
        have h2 : ((l + r / K) + d) ^ 3 * (((l + r / K) + d) ^ 3)⁻¹ ≤
            (64 * (max l d) ^ 3) * (((l + r / K) + d) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hcub (by positivity)
        linarith
      have hMqq : 0 ≤ M / (q * q') := by positivity
      calc M / (q * q') * ((max l d) ^ 3)⁻¹
          ≤ M / (q * q') * (64 * (((l + r / K) + d) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv hMqq
        _ = 64 * M / (q * q') * (((l + r / K) + d) ^ 3)⁻¹ := by ring
  -- Integrate `t' ∈ J` for each `t ∈ J`, then compare with `BIntegrand lstar`.
  have houter : ∀ t ∈ J,
      ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) := by
    intro t htJ
    set r : ℝ := ‖Xpos t - Zpos t‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ Rmax := hXZ_bdd t htJ
    have hc_pos : 0 < l + r / K := by positivity
    have hae : ∀ᵐ t' ∂(volume.restrict J),
        ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q')) *
            ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) := by
      have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact hpair t htJ t' ht'J hne.symm
    have hint_t' :
        ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0 ≤
          ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) := by
      calc ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
          ≤ ∫⁻ t' in J, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (64 * M / (q * q')) *
              ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (64 * M / (q * q')) *
              ∫⁻ t' : ℝ, ENNReal.ofReal ((((l + r / K) + |t - t'|) ^ 3)⁻¹) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (64 * M / (q * q')) * ENNReal.ofReal (((l + r / K) ^ 2)⁻¹) := by
            gcongr; exact lintegral_inv_add_abs_pow_three_le hc_pos t
        _ = ENNReal.ofReal (64 * M / (q * q') * ((l + r / K) ^ 2)⁻¹) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    refine hint_t'.trans ?_
    dsimp only [BIntegrand]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      unfold C_WW
      have hM_nn : 0 ≤ M := hM_pos.le
      have hmax_nn : 0 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
        le_trans (by positivity) (le_max_left _ _)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    -- Key algebraic comparison: `((l + r/K)^2)⁻¹ ≤ K^2 * max (...) * (lstar / l) * ((lstar + r)^2)⁻¹`.
    have hcomp : ((l + r / K) ^ 2)⁻¹ ≤
        K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
          (lstar / l) * ((lstar + r) ^ 2)⁻¹ := by
      have hlKr : l + r / K = (K * l + r) / K := by field_simp [ne_of_gt hK_pos]
      rw [hlKr, div_pow, inv_div]
      by_cases hl1 : l ≤ 1
      · have hls : lstar = l := min_eq_right hl1
        rw [hls, div_self (ne_of_gt hl_pos), mul_one]
        have hmin_pos : 0 < min K 1 := lt_min hK_pos zero_lt_one
        have hKL : min K 1 * (l + r) ≤ K * l + r := by
          have h1 : min K 1 ≤ K := min_le_left K 1
          have h2 : min K 1 ≤ 1 := min_le_right K 1
          nlinarith
        have hsq : (min K 1) ^ 2 * (l + r) ^ 2 ≤ (K * l + r) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKL 2
        have hinv_le : ((K * l + r) ^ 2)⁻¹ ≤ (min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹ := by
          rw [inv_pow, ← mul_inv]
          exact inv_anti₀ (by positivity) hsq
        have hle_max : (min K 1)⁻¹ ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_left _ _
        calc K ^ 2 / (K * l + r) ^ 2
            = K ^ 2 * ((K * l + r) ^ 2)⁻¹ := by ring
          _ ≤ K ^ 2 * ((min K 1)⁻¹ ^ 2 * ((l + r) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ ≤ K ^ 2 * (max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹) := by
              gcongr
          _ = K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) * ((l + r) ^ 2)⁻¹ := by ring
      · have hl_gt : 1 < l := lt_of_not_ge hl1
        have hls : lstar = 1 := min_eq_left hl_gt.le
        rw [hls]
        have h1 : (K * l) ^ 2 ≤ (K * l + r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 : (1 + r) ^ 2 ≤ (1 + Rmax) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := by nlinarith
        have hinv_le : K ^ 2 / (K * l + r) ^ 2 ≤
            K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ := by
          have hpos_den : 0 < (K * l + r) ^ 2 := by positivity
          have hpos_1r : 0 < (1 + r) ^ 2 := by positivity
          have hsimpl : K ^ 2 * ((1 + Rmax) ^ 2 / K ^ 2) * (1 / l) * ((1 + r) ^ 2)⁻¹ =
              (1 + Rmax) ^ 2 / (l * (1 + r) ^ 2) := by
            field_simp [ne_of_gt hK_pos, ne_of_gt hl_pos, ne_of_gt hpos_1r]
          rw [hsimpl, div_le_div_iff₀ hpos_den (by positivity)]
          have : K ^ 2 * (l * (1 + r) ^ 2) ≤ (K * l) ^ 2 * (1 + Rmax) ^ 2 := by
            have : K ^ 2 * (l * (1 + r) ^ 2) ≤ K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) := by
              have : (1 + r) ^ 2 ≤ l * (1 + Rmax) ^ 2 := h3
              nlinarith [sq_nonneg K]
            nlinarith [show (K * l) ^ 2 * (1 + Rmax) ^ 2 = K ^ 2 * (l * (l * (1 + Rmax) ^ 2)) by ring]
          nlinarith
        have hle_max : (1 + Rmax) ^ 2 / K ^ 2 ≤ max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) :=
          le_max_right _ _
        refine hinv_le.trans ?_
        gcongr
    have hcoeff :
        B.C_WW C3 L Rmax * b / (q * q' * l) * (lstar / b * ((lstar + r) ^ 2)⁻¹) =
          64 * M / (q * q') * (K ^ 2 * max ((min K 1)⁻¹ ^ 2) ((1 + Rmax) ^ 2 / K ^ 2) *
            (lstar / l) * ((lstar + r) ^ 2)⁻¹) := by
      dsimp only [C_WW, M, K]
      field_simp [ne_of_gt hb, ne_of_gt hq, ne_of_gt hq', ne_of_gt hl_pos]
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  calc ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z : PhasePoint, H t z * H' t' z ∂μ0
      ≤ ∫⁻ t in J, ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * BIntegrand lstar Xpos Zpos t) :=
        setLIntegral_mono' hJ_meas houter
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) *
          (ENNReal.ofReal (lstar / b) * ∫⁻ t in J, BIntegrand lstar Xpos Zpos t) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ = ENNReal.ofReal (B.C_WW C3 L Rmax * b / (q * q' * l)) * BTest J b lstar Xpos Zpos := rfl


end IntervalBackground
end
end CoulombR12
