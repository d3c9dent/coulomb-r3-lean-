import CoulombR12.Kernels.Mixed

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

/-! ### Part 3: Lemma `l:path` (iterated path integral bound, `eq:path`) -/

/-- Position bound on `[-Tbar, T]` for characteristics starting in `support (B.f 0)`:
`‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax`. -/
lemma flow_pos_norm_le_on_support {z : PhasePoint} (hz : B.f 0 z ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (-B.Tbar) B.T) :
    ‖(B.Ψ 0 s z).1‖ ≤ 2 * B.C0 + B.Emax := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hx0 : ‖z.1‖ ≤ B.C0 := by linarith [norm_nonneg z.2]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hlip := B.flow_pos_lipschitz_on_support hz hs h0_mem
  rw [B.hΨ_self 0 z, sub_zero] at hlip
  have habs : |s| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, B.hTbar_le, B.hT_le_one], hs.2.trans B.hT_le_one⟩
  have htri : ‖(B.Ψ 0 s z).1‖ ≤ ‖z.1‖ + ‖(B.Ψ 0 s z).1 - z.1‖ := by
    have h := norm_add_le z.1 ((B.Ψ 0 s z).1 - z.1)
    have heq : z.1 + ((B.Ψ 0 s z).1 - z.1) = (B.Ψ 0 s z).1 := by abel
    rwa [heq] at h
  have hCE : 0 ≤ B.C0 + B.Emax := by linarith [B.hC0, B.hEmax]
  nlinarith

/-- Iterated expectation `E_{Z_1, ..., Z_k}[∏_{j=1}^{k+1} W_{p_j, q_j}(Z_{j-1}, Z_j)]`
along a path of `d = k + 1` encounter tests from `(Xpos, Xvel)` to `(Zpos, Zvel)`
with `k` independent intermediate characteristics distributed according to `phaseDensity (B.f 0)`. -/
noncomputable def pathExpectation (J : Set ℝ) (C3 : ℝ)
    (Xpos Xvel Zpos Zvel : ℝ → R3) :
    ∀ (k : ℕ), (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞
  | 0, p, q => WTest J C3 (p 0) (q 0) Xpos Xvel Zpos Zvel
  | k + 1, p, q =>
      ∫⁻ z : PhasePoint,
        pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          k (fun i => p i.castSucc) (fun i => q i.castSucc) *
        WTest J C3 (p (Fin.last (k + 1))) (q (Fin.last (k + 1)))
          (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
        ∂(phaseDensity (B.f 0))

/-- Helper: `lintegral` with respect to `phaseDensity (B.f 0)` only sees points with `B.f 0 z ≠ 0`. -/
private lemma lintegral_phaseDensity_mono_on_support {f g : PhasePoint → ℝ≥0∞}
    (h : ∀ z : PhasePoint, B.f 0 z ≠ 0 → f z ≤ g z) :
    ∫⁻ z : PhasePoint, f z ∂(phaseDensity (B.f 0)) ≤
      ∫⁻ z : PhasePoint, g z ∂(phaseDensity (B.f 0)) := by
  refine lintegral_mono_ae ?_
  unfold phaseDensity
  rw [ae_withDensity_iff (B.hf_meas 0).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun z hnz => h z ?_
  intro hf0; apply hnz; simp [hf0]

/-- Path constant `C_path` for `k ≥ 1` intermediate vertices (`d = k + 1 ≥ 2`). -/
noncomputable def C_path (C3 L R0 : ℝ) (k : ℕ) : ℝ :=
  let Lmax : ℝ := max L (B.C0 + B.Emax)
  let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
  B.C_WW C3 Lmax Rmax * (B.C_mixed C3 Rmax) ^ (k - 1)

lemma C_WW_nonneg {C3 L Rmax : ℝ} (hC3 : 0 < C3) : 0 ≤ B.C_WW C3 L Rmax := by
  unfold C_WW
  have h1 : 0 ≤ B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := B.hCf; have := unitBallVolumeR3_pos; positivity
  have hM : 0 ≤ max (B.Cf * unitBallVolumeR3 ^ 2 * C3 ^ 6)
      (B.Cf * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 6) :=
    le_trans h1 (le_max_left _ _)
  have hK : 0 ≤ max (2 * C3) (B.C0 + B.Emax + L) := le_trans (by positivity) (le_max_left _ _)
  have hmax : 0 ≤ max ((min (max (2 * C3) (B.C0 + B.Emax + L)) 1)⁻¹ ^ 2)
      ((1 + Rmax) ^ 2 / (max (2 * C3) (B.C0 + B.Emax + L)) ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  positivity

lemma C_mixed_nonneg {C3 Rmax : ℝ} : 0 ≤ B.C_mixed C3 Rmax := by
  unfold C_mixed; positivity

/-- **Lemma `l:path` (case `d = 2`, i.e., `k = 1`)**:
`pathExpectation ... 1 p q ≤ C_WW * B_{l_*}(X, Z)` with `l_* ∈ [b, 1]`. -/
lemma lemma_2_3_path_two {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b L Rmax : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hRmax : 0 ≤ Rmax)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax)
    {p q : Fin 2 → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    ∃ lam : ℝ, lam ∈ Icc b 1 ∧
      B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q ≤
        ENNReal.ofReal (B.C_WW C3 L Rmax) * BTest J b lam Xpos Zpos := by
  let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
  have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
  have hl_ge_b : b ≤ l := by
    have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
      rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
      have := hpq 0
      nlinarith [hq 1]
    have h2 : b ≤ b / (q 0 * q 1) := by
      rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
      have hq01 : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
      nlinarith
    exact (h2.trans h1).trans hl_ge_ratio
  have hcoeff_le : B.C_WW C3 L Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 L Rmax := by
    have hden_ge : b ≤ q 0 * q 1 * l := by
      have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
      have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
        mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
      linarith [hpq 0]
    have hden_pos : 0 < q 0 * q 1 * l := lt_of_lt_of_le hb hden_ge
    rw [div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
  refine ⟨min 1 l, ⟨le_min hb1 hl_ge_b, min_le_left 1 l⟩, ?_⟩
  have hWW := B.lemma_2_2_WW hJ_meas hJ_sub localJ hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
    hl_ge_b hL hRmax hXpos hXvel hZpos hZvel hZ_lip hXZ_bdd
  have hrew : B.pathExpectation J C3 Xpos Xvel Zpos Zvel 1 p q =
      ∫⁻ z : PhasePoint,
        WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) *
          WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
            ∂(phaseDensity (B.f 0)) := rfl
  rw [hrew]
  refine hWW.trans ?_
  gcongr

/-- **Lemma `l:path` (case `d ≥ 3`, i.e., `k ≥ 2`)**:
integrating out `Z_1, ..., Z_k` produces `≤ C_path * B_1(X, Z)` (even when `Z = X`). -/
theorem lemma_2_3_path_B1 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (_hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) :
    ∀ (m : ℕ) {Zpos Zvel : ℝ → R3},
      Measurable Zpos → Measurable Zvel →
      (∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax) →
      ∀ {p q : Fin (m + 3) → ℝ},
        (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, q i ≤ 1) → (∀ i, b ≤ p i * q i) →
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := by
  intro m
  induction m with
  | zero =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    -- Fix `lam ∈ [b, 1]` from the first two scales `(p 0, q 0)` and `(p 1, q 1)`.
    let l : ℝ := max (p 0 / q 1) (p 1 / q 0)
    let lam : ℝ := min 1 l
    have hlam_pos : 0 < lam := by
      have hl_ge : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans (le_max_left _ _)
      exact lt_min zero_lt_one (lt_of_lt_of_le hb hl_ge)
    -- Step 1: bound the inner `pathExpectation ... 1` for every `z ∈ support (B.f 0)`.
    have hinner : ∀ z : PhasePoint, B.f 0 z ≠ 0 →
        B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
          1 (fun i => p i.castSucc) (fun i => q i.castSucc) ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) * BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) := by
      intro z hfz
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖(B.Ψ 0 t' z).1 - (B.Ψ 0 t z).1‖ ≤ Lmax * |t - t'| := by
        intro t htJ t' ht'J
        have h1 := B.flow_pos_lipschitz_on_support hfz (hJ_sub ht'J) (hJ_sub htJ)
        rw [abs_sub_comm t' t] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right L _) (abs_nonneg _))
      have hz_bdd : ∀ t ∈ J, ‖Xpos t - (B.Ψ 0 t z).1‖ ≤ Rmax := by
        intro t htJ
        have h1 := norm_sub_le (Xpos t) (B.Ψ 0 t z).1
        have h2 := hX_bdd t htJ
        have h3 := B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)
        dsimp only [Rmax]; linarith
      have hl_ge_ratio : p 0 / q 1 ≤ l := le_max_left _ _
      have hl_ge_b : b ≤ l := by
        have h1 : b / (q 0 * q 1) ≤ p 0 / q 1 := by
          rw [div_le_div_iff₀ (mul_pos (hq 0) (hq 1)) (hq 1)]
          nlinarith [hpq 0, hq 1]
        have h2 : b ≤ b / (q 0 * q 1) := by
          rw [le_div_iff₀ (mul_pos (hq 0) (hq 1))]
          have : q 0 * q 1 ≤ 1 := by nlinarith [hq 0, hq1 0, hq 1, hq1 1]
          nlinarith
        exact (h2.trans h1).trans hl_ge_ratio
      have hcoeff_le : B.C_WW C3 Lmax Rmax * b / (q 0 * q 1 * l) ≤ B.C_WW C3 Lmax Rmax := by
        have hden_ge : b ≤ q 0 * q 1 * l := by
          have h1 : p 0 * q 0 = q 0 * q 1 * (p 0 / q 1) := by field_simp [ne_of_gt (hq 1)]
          have h2 : q 0 * q 1 * (p 0 / q 1) ≤ q 0 * q 1 * l :=
            mul_le_mul_of_nonneg_left hl_ge_ratio (mul_nonneg (hq 0).le (hq 1).le)
          linarith [hpq 0]
        rw [div_le_iff₀ (lt_of_lt_of_le hb hden_ge)]
        exact mul_le_mul_of_nonneg_left hden_ge (B.C_WW_nonneg hC3)
      have hWW := B.lemma_2_2_WW hJ_meas hJ_sub localJ hC3 hb (hp 0) (hq 0) (hq1 0) (hp 1) (hq 1) (hq1 1)
        hl_ge_b hLmax hRmax hXpos hXvel hz_pos_m hz_vel_m hz_lip hz_bdd
      have hrew : B.pathExpectation J C3 Xpos Xvel (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2)
            1 (fun i => p i.castSucc) (fun i => q i.castSucc) =
          ∫⁻ w : PhasePoint,
            WTest J C3 (p 0) (q 0) Xpos Xvel (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2) *
              WTest J C3 (p 1) (q 1) (fun s => (B.Ψ 0 s w).1) (fun s => (B.Ψ 0 s w).2)
                (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) ∂(phaseDensity (B.f 0)) := rfl
      rw [hrew]
      exact hWW.trans (by gcongr)
    -- Step 2: integrate out `z` via `lemma_2_2_mixed`.
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel 2 p q ≤
          ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinner z hfz) zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub localJ hC3 hb hlam_pos
      (hp (Fin.last 2)) (hq (Fin.last 2)) (hq1 (Fin.last 2)) hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            ∫⁻ z : PhasePoint,
              BTest J b lam Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last 2)) (q (Fin.last 2))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_WW C3 Lmax Rmax) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 2) * BTest J b 1 Xpos Zpos := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (B.C_WW_nonneg hC3)]
          congr 2; dsimp only [C_path, Lmax, Rmax]; ring
  | succ m ih =>
    intro Zpos Zvel hZpos hZvel hZ_bdd p q hp hq hq1 hpq
    let Lmax : ℝ := max L (B.C0 + B.Emax)
    let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
    have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
    have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
      have := norm_sub_le (Xpos t) (Zpos t)
      have := hX_bdd t htJ
      have := hZ_bdd t htJ
      dsimp only [Rmax]; linarith
    have hstep1 :
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 3) p q ≤
          ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0)) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine B.lintegral_phaseDensity_mono_on_support fun z hfz => ?_
      have hz_pos_m : Measurable (fun s => (B.Ψ 0 s z).1) :=
        measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_vel_m : Measurable (fun s => (B.Ψ 0 s z).2) :=
        measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_id.prodMk (measurable_const (a := z))))
      have hz_bdd : ∀ t ∈ J, ‖(B.Ψ 0 t z).1‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [B.flow_pos_norm_le_on_support hfz (hJ_sub htJ)]
      have hih := ih hz_pos_m hz_vel_m hz_bdd
        (fun i => hp i.castSucc) (fun i => hq i.castSucc)
        (fun i => hq1 i.castSucc) (fun i => hpq i.castSucc)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hih zero_le
    refine hstep1.trans ?_
    have hmix := B.lemma_2_2_mixed hJ_meas hJ_sub localJ hC3 hb zero_lt_one
      (hp (Fin.last (m + 3))) (hq (Fin.last (m + 3))) (hq1 (Fin.last (m + 3)))
      hRmax hXpos hZpos hZvel hXZ_bdd
    calc ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            ∫⁻ z : PhasePoint,
              BTest J b 1 Xpos (fun s => (B.Ψ 0 s z).1) *
                WTest J C3 (p (Fin.last (m + 3))) (q (Fin.last (m + 3)))
                  (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) Zpos Zvel
                    ∂(phaseDensity (B.f 0))
        ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) *
            (ENNReal.ofReal (B.C_mixed C3 Rmax) * BTest J b 1 Xpos Zpos) := by gcongr
      _ = ENNReal.ofReal (B.C_path C3 L R0 (m + 3)) * BTest J b 1 Xpos Zpos := by
          have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
            unfold C_path
            exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCnn]
          congr 2; dsimp only [C_path, Lmax, Rmax]
          rw [show m + 3 - 1 = (m + 2 - 1) + 1 by omega, pow_succ]; ring

/-- **Lemma `l:path` (`eq:path`)**: for any `d = k + 1 ≥ 2` (`k ≥ 1`) with `p_j q_j ≥ b`,
`pathExpectation ... k p q ≤ C_path * ⨆ lam ∈ Icc b 1, BTest J b lam Xpos Zpos`. -/
theorem lemma_2_3_path {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k) *
        ⨆ (lam : ℝ) (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      let Lmax : ℝ := max L (B.C0 + B.Emax)
      let Rmax : ℝ := 2 * R0 + 2 * B.C0 + B.Emax
      have hLmax : 0 ≤ Lmax := le_trans hL (le_max_left _ _)
      have hRmax : 0 ≤ Rmax := by linarith [B.hC0, B.hEmax]
      have hZ_lip' : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ Lmax * |t - t'| :=
        fun t htJ t' ht'J => (hZ_lip t htJ t' ht'J).trans
          (mul_le_mul_of_nonneg_right (le_max_left L _) (abs_nonneg _))
      have hXZ_bdd : ∀ t ∈ J, ‖Xpos t - Zpos t‖ ≤ Rmax := fun t htJ => by
        have := norm_sub_le (Xpos t) (Zpos t)
        have := hX_bdd t htJ; have := hZ_bdd t htJ
        dsimp only [Rmax]; linarith [B.hC0, B.hEmax]
      obtain ⟨lam, hlam_mem, hle⟩ := B.lemma_2_3_path_two hJ_meas hJ_sub localJ hC3 hb hb1 hLmax hRmax
        hXpos hXvel hZpos hZvel hZ_lip' hXZ_bdd hp hq hq1 hpq
      refine hle.trans ?_
      have hCeq : B.C_path C3 L R0 1 = B.C_WW C3 Lmax Rmax := by
        dsimp only [C_path, Lmax, Rmax]; simp
      rw [hCeq]
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) hlam_mem
    | succ m =>
      have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
        linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
      have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub localJ hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
        m hZpos hZvel hZ_bdd' hp hq hq1 hpq
      refine hle.trans ?_
      gcongr
      exact le_biSup (fun lam => BTest J b lam Xpos Zpos) ⟨hb1, le_rfl⟩

/-- **Lemma `l:path` (second assertion, `d ≥ 3`)**: for `d = k + 1 ≥ 3` (`k ≥ 2`), the path
expectation is bounded by `2 * C_path / b`, even when `Z = X`. -/
theorem lemma_2_3_path_ge_three {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    (localJ : B.Short J)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {m : ℕ} {p q : Fin (m + 3) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
      ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
  have hZ_bdd' : ∀ t ∈ J, ‖Zpos t‖ ≤ R0 + 2 * B.C0 + B.Emax := fun t htJ => by
    linarith [hZ_bdd t htJ, B.hC0, B.hEmax]
  have hle := B.lemma_2_3_path_B1 hJ_meas hJ_sub localJ hC3 hb hb1 hL hR0 hXpos hXvel hX_bdd
    m hZpos hZvel hZ_bdd' hp hq hq1 hpq
  have hB1_le : BTest J b 1 Xpos Zpos ≤ ENNReal.ofReal (2 / b) := by
    unfold BTest
    have hint_le : ∫⁻ t in J, BIntegrand 1 Xpos Zpos t ≤ volume J := by
      calc ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
          ≤ ∫⁻ _ in J, (1 : ℝ≥0∞) := by
            refine setLIntegral_mono' hJ_meas fun t _ => ?_
            dsimp only [BIntegrand]
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 : ℝ) ≤ (1 + ‖Xpos t - Zpos t‖) ^ 2 := by
              nlinarith [norm_nonneg (Xpos t - Zpos t)]
            exact inv_le_one_of_one_le₀ h1
        _ = volume J := by simp
    have hvol_le : volume J ≤ ENNReal.ofReal 2 := by
      calc volume J ≤ volume (Icc (-B.Tbar) B.T) := measure_mono hJ_sub
        _ = ENNReal.ofReal (B.T - (-B.Tbar)) := Real.volume_Icc
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith [B.hTbar_le, B.hT_le_one])
    calc ENNReal.ofReal (1 / b) * ∫⁻ t in J, BIntegrand 1 Xpos Zpos t
        ≤ ENNReal.ofReal (1 / b) * ENNReal.ofReal 2 := by gcongr; exact hint_le.trans hvol_le
      _ = ENNReal.ofReal (2 / b) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hCnn : 0 ≤ B.C_path C3 L R0 (m + 2) := by
    unfold C_path
    exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
  calc B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q
      ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * BTest J b 1 Xpos Zpos := hle
    _ ≤ ENNReal.ofReal (B.C_path C3 L R0 (m + 2)) * ENNReal.ofReal (2 / b) := by gcongr
    _ = ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) := by
        rw [← ENNReal.ofReal_mul hCnn]; congr 1; ring


end IntervalBackground
end
end CoulombR12
