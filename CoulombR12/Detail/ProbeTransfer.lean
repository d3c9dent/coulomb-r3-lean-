import CoulombR3.Section1.ProbeIntervals

/-! Uniform version of the transfer step from ATG Section1.ProbeProof. The constant is fixed before γ. The four private auxiliary proofs for short prefixes are reproduced locally. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory

/-- A single-particle background characteristic `TestGroup 1` on `[0, s₁]` started from `z₀`
with `‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0` and zero perturbation `g = 0`.  Used for the tiny-prefix case
`s < N⁻²⁰` where `TG` itself is only defined up to `s`. -/
private noncomputable def singleParticleTestGroup (B : VlasovBackground) (N : ℕ) (hN3 : 3 ≤ N)
    (s₁ : ℝ) (hs₁0 : 0 ≤ s₁) (hs₁T : s₁ ≤ B.T) (z₀ : PhasePoint)
    (hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0) : TestGroup 1 where
  N := (N : ℝ)
  hN := by exact_mod_cast (by omega : 0 < N)
  L₀ := B.L0
  hL₀ := B.hL0
  t₀ := 0
  t₁ := s₁
  ht := hs₁0
  cls := fun _ => 0
  x := fun _ t => (B.Φ t z₀).1
  v := fun _ t => (B.Φ t z₀).2
  u := fun _ t => (B.Φ t z₀).2
  g := fun _ _ => 0
  F := fun _ t => B.E t (B.Φ t z₀).1
  B := fun _ _ => 0
  hsep := fun i j _ hne => absurd (Subsingleton.elim i j) hne
  hx_cont := fun _ => (B.hΦ_cont_pos z₀).mono (Icc_subset_Icc_right hs₁T)
  hv_cont := fun _ => (B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right hs₁T)
  hv_eq := fun _ _ _ => by simp
  hF_int := fun _ => by
    have hcont : ContinuousOn (fun t => B.E t (B.Φ t z₀).1) (Icc 0 s₁) :=
      B.hE_cont.comp (continuousOn_id.prodMk ((B.hΦ_cont_pos z₀).mono (Icc_subset_Icc_right hs₁T)))
        (fun t ht => ⟨⟨ht.1, ht.2.trans hs₁T⟩, trivial⟩)
    exact hcont.intervalIntegrable_of_Icc hs₁0
  hB_int := fun _ => intervalIntegrable_const
  hx_int := fun _ a ha b hb => by
    have haT : a ∈ Icc 0 B.T := ⟨ha.1, ha.2.trans hs₁T⟩
    have hbT : b ∈ Icc 0 B.T := ⟨hb.1, hb.2.trans hs₁T⟩
    have h1 := B.hΦ_ode_pos a haT z₀
    have h2 := B.hΦ_ode_pos b hbT z₀
    have hint_a : IntervalIntegrable (fun t => (B.Φ t z₀).2) volume 0 a :=
      ((B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right haT.2)).intervalIntegrable_of_Icc ha.1
    have hint_b : IntervalIntegrable (fun t => (B.Φ t z₀).2) volume 0 b :=
      ((B.hΦ_cont_vel z₀).mono (Icc_subset_Icc_right hbT.2)).intervalIntegrable_of_Icc hb.1
    have hsub := intervalIntegral.integral_add_adjacent_intervals hint_a
      (hint_a.symm.trans hint_b)
    -- Use `∫_a^b = ∫_0^b - ∫_0^a`:
    have hab_eq : ∫ u in a..b, (B.Φ u z₀).2 = (∫ u in (0 : ℝ)..b, (B.Φ u z₀).2) - ∫ u in (0 : ℝ)..a, (B.Φ u z₀).2 := by
      have h := intervalIntegral.integral_add_adjacent_intervals hint_a
        (by
          have hsub_uIcc : uIcc a b ⊆ Icc 0 B.T := Set.uIcc_subset_Icc haT hbT
          exact ((B.hΦ_cont_vel z₀).mono hsub_uIcc).intervalIntegrable)
      exact eq_sub_of_add_eq' h
    rw [hab_eq, ← h1, ← h2]
    abel
  hu_int := fun i a ha b hb => by
    have haT : a ∈ Icc 0 B.T := ⟨ha.1, ha.2.trans hs₁T⟩
    have hbT : b ∈ Icc 0 B.T := ⟨hb.1, hb.2.trans hs₁T⟩
    have h1 := B.hΦ_ode_vel a haT z₀
    have h2 := B.hΦ_ode_vel b hbT z₀
    have hcontE : ContinuousOn (fun t => B.E t (B.Φ t z₀).1) (Icc 0 B.T) :=
      B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z₀)) (fun t ht => ⟨ht, trivial⟩)
    have hint_a : IntervalIntegrable (fun t => B.E t (B.Φ t z₀).1) volume 0 a :=
      (hcontE.mono (Icc_subset_Icc_right haT.2)).intervalIntegrable_of_Icc ha.1
    have hint_ab : IntervalIntegrable (fun t => B.E t (B.Φ t z₀).1) volume a b := by
      have hsub_uIcc : uIcc a b ⊆ Icc 0 B.T := Set.uIcc_subset_Icc haT hbT
      exact (hcontE.mono hsub_uIcc).intervalIntegrable
    have hab_eq : ∫ u in a..b, B.E u (B.Φ u z₀).1 =
        (∫ u in (0 : ℝ)..b, B.E u (B.Φ u z₀).1) - ∫ u in (0 : ℝ)..a, B.E u (B.Φ u z₀).1 :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab)
    have hpart : (Finset.univ.filter fun j : Fin 1 => (0 : ℕ) = 0 ∧ i ≠ j) = ∅ := by
      ext j; simp [Subsingleton.elim i j]
    rw [hpart]
    simp only [Finset.sum_empty, smul_zero, zero_add, add_zero]
    rw [hab_eq, ← h1, ← h2]
    abel
  hF_lip := fun _ _ t ht => by
    have htT : t ∈ Icc 0 B.T := ⟨ht.1, ht.2.trans hs₁T⟩
    exact B.hE_lip t htT _ _
  ht₀ := rfl
  s_le_one := hs₁T.trans B.hT_le_one
  hN3 := by exact_mod_cast hN3
  G := 1
  hG := zero_le_one
  C₀ := B.C0
  hC₀ := by linarith [B.hC0]
  Emax := B.Emax
  hEmax := B.hEmax
  hB_zero := fun _ _ => rfl
  hF_bound := fun _ t ht => B.hE_bound t ⟨ht.1, ht.2.trans hs₁T⟩ _
  hg_bound := fun _ _ _ => by simp only [norm_zero]; positivity
  hinit_xv := fun _ => by simpa [B.Phi_zero z₀] using hz₀
  hinit_sep := fun i j _ hne => absurd (Subsingleton.elim i j) hne

private lemma singleParticleTestGroup_isNetGroup (B : VlasovBackground) (N : ℕ) (hN3 : 3 ≤ N)
    (R s₁ : ℝ) (hR0 : 0 < R) (hs₁0 : 0 ≤ s₁) (hs₁T : s₁ ≤ B.T) (z₀ : PhasePoint)
    (hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0) :
    IsNetGroup B.E B.L0 B.C0 B.Emax (R * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s₁
      (singleParticleTestGroup B N hN3 s₁ hs₁0 hs₁T z₀ hz₀).cls
      (singleParticleTestGroup B N hN3 s₁ hs₁0 hs₁T z₀ hz₀) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => ?_⟩
  simp only [singleParticleTestGroup, norm_zero]
  positivity

/-- Trivial length-based bounds on `probeSingularIntegral` (`ν = 2, 3`) and `probeFieldIntegral`
over any measurable subset `D ⊆ Icc a b` (`a ≤ b`). -/
private lemma probe_trivial_integral_bounds (_B : VlasovBackground)
    {X X' Y U : ℝ → R3} {R a b : ℝ} (hR0 : 0 < R) (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hU : ContinuousOn U (Icc a b)) :
    probeSingularIntegral X X' Y U R (Icc a b) 2 ≤ (b - a) * (R ^ 2)⁻¹ ∧
    probeSingularIntegral X X' Y U R (Icc a b) 3 ≤ (b - a) * (R ^ 3)⁻¹ ∧
    ‖probeFieldIntegral X X' Y U R (Icc a b)‖ ≤ (b - a) * (R ^ 2)⁻¹ := by
  let D : Set ℝ := Icc a b ∩ {t | probeD R X' U t ≤ probeR X Y t}
  have hr_cont : ContinuousOn (probeR X Y) (Icc a b) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn (probeD R X' U) (Icc a b) := continuousOn_probeD hR0 hX' hU
  have hD_meas : MeasurableSet D := by
    have hr_ext := hr_cont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    have hd_ext := hd_cont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    have heq : D = Icc a b ∩ {t | (Icc a b).piecewise (probeD R X' U) (fun _ => 0) t ≤
        (Icc a b).piecewise (probeR X Y) (fun _ => 0) t} := by
      ext t; by_cases ht : t ∈ Icc a b <;> simp [D, ht]
    rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_ext hr_ext)
  have hD_fin : volume D < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
  have hD_vol : volume.real D ≤ b - a := by
    have h1 : volume D ≤ volume (Icc a b) := measure_mono Set.inter_subset_left
    have h2 : volume.real D ≤ volume.real (Icc a b) :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne h1
    simpa [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using h2
  have hd_geR : ∀ t, R ≤ probeD R X' U t := by
    intro t; unfold probeD probeB
    exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hR0) (le_max_left _ _)))).mpr
      (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt R) ‖X' t - U t‖)])
  have hpow_le : ∀ (ν : ℕ), 1 ≤ ν → ∀ t ∈ D, (probeR X Y t ^ ν)⁻¹ ≤ (R ^ ν)⁻¹ := by
    intro ν hν t ht
    have hr_ge : R ≤ probeR X Y t := (hd_geR t).trans ht.2
    exact inv_anti₀ (pow_pos hR0 ν) (pow_le_pow_left₀ hR0.le hr_ge ν)
  have hsing_le : ∀ (ν : ℕ), 1 ≤ ν → probeSingularIntegral X X' Y U R (Icc a b) ν ≤ (b - a) * (R ^ ν)⁻¹ := by
    intro ν hν
    unfold probeSingularIntegral probeRawIntegral
    have hcont : ContinuousOn (fun t => (probeR X Y t ^ ν)⁻¹) D :=
      ((hr_cont.mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
        pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hR0 ((hd_geR t).trans ht.2)))
    have hint : IntegrableOn (fun t => (probeR X Y t ^ ν)⁻¹) D volume := by
      refine IntegrableOn.of_bound hD_fin (hcont.aestronglyMeasurable hD_meas) ((R ^ ν)⁻¹) ?_
      filter_upwards [ae_restrict_mem hD_meas] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
      exact hpow_le ν hν t ht
    have h1 := setIntegral_mono_on hint (integrableOn_const (hs := hD_fin.ne)) hD_meas (hpow_le ν hν)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hD_vol (by positivity))
  refine ⟨hsing_le 2 (by norm_num), hsing_le 3 (by norm_num), ?_⟩
  have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [coulombK]
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      unfold coulombK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      field_simp [ne_of_gt hpos]
  calc ‖probeFieldIntegral X X' Y U R (Icc a b)‖
      ≤ ∫ t in D, ‖coulombK (X t - Y t)‖ ∂volume := norm_integral_le_integral_norm _
    _ = probeSingularIntegral X X' Y U R (Icc a b) 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by
          dsimp only; rw [hnorm_K (X t - Y t)]; rfl)
    _ ≤ (b - a) * (R ^ 2)⁻¹ := hsing_le 2 (by norm_num)

/-- Characteristic position and velocity change over any subinterval `[t₁, t₂] ⊆ [0, B.T]`,
assuming `‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0`. -/
private lemma characteristic_lip_on_Icc (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (l : Fin N)
    (hsupp : ‖(S.Z l ω).1‖ + ‖(S.Z l ω).2‖ ≤ B.C0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) B.T) (ht₂ : t₂ ∈ Icc (0 : ℝ) B.T) (hle : t₁ ≤ t₂) :
    ‖S.Y l t₂ ω - S.Y l t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) ∧
    ‖S.U l t₂ ω - S.U l t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
  have hcontE : ContinuousOn (fun u => B.E u (S.Y l u ω)) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (S.continuousOn_Y l ω)) (fun u hu => ⟨hu, trivial⟩)
  have hU_diff : S.U l t₂ ω - S.U l t₁ ω = ∫ u in t₁..t₂, B.E u (S.Y l u ω) := by
    have h1 := S.U_sub l ω ht₁
    have h2 := S.U_sub l ω ht₂
    have ha : IntervalIntegrable (fun u => B.E u (S.Y l u ω)) volume 0 t₁ :=
      (hcontE.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => B.E u (S.Y l u ω)) volume t₁ t₂ :=
      (hcontE.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]; abel
  have hU_bound : ‖S.U l t₂ ω - S.U l t₁ ω‖ ≤ B.Emax * (t₂ - t₁) := by
    rw [hU_diff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := B.Emax)
      (f := fun u => B.E u (S.Y l u ω)) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact B.hE_bound u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩ _
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  have hU_abs : ∀ u ∈ Icc (0 : ℝ) B.T, ‖S.U l u ω‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hsub := S.U_sub l ω hu
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := B.Emax)
      (f := fun s => B.E s (S.Y l s ω)) fun s hs => by
        rw [uIoc_of_le hu.1] at hs
        exact B.hE_bound s ⟨hs.1.le, hs.2.trans hu.2⟩ _
    have hU0 : ‖(S.Z l ω).2‖ ≤ B.C0 := by linarith [norm_nonneg (S.Z l ω).1]
    have hlen : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans B.hT_le_one
    have h1 : ‖S.U l u ω - (S.Z l ω).2‖ ≤ B.Emax := by
      rw [hsub]
      calc ‖∫ s in (0 : ℝ)..u, B.E s (S.Y l s ω)‖ ≤ B.Emax * |u - 0| := hint
        _ ≤ B.Emax * 1 := mul_le_mul_of_nonneg_left hlen B.hEmax
        _ = B.Emax := mul_one _
    calc ‖S.U l u ω‖ = ‖(S.U l u ω - (S.Z l ω).2) + (S.Z l ω).2‖ := by abel_nf
      _ ≤ ‖S.U l u ω - (S.Z l ω).2‖ + ‖(S.Z l ω).2‖ := norm_add_le _ _
      _ ≤ B.C0 + B.Emax := by linarith
  have hY_diff : S.Y l t₂ ω - S.Y l t₁ ω = ∫ u in t₁..t₂, S.U l u ω := by
    have h1 := S.Y_sub l ω ht₁
    have h2 := S.Y_sub l ω ht₂
    have ha : IntervalIntegrable (fun u => S.U l u ω) volume 0 t₁ :=
      ((S.continuousOn_U l ω).mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
    have hab : IntervalIntegrable (fun u => S.U l u ω) volume t₁ t₂ :=
      ((S.continuousOn_U l ω).mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc hle
    have h3 := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hab)
    rw [h3, ← h1, ← h2]; abel
  have hY_bound : ‖S.Y l t₂ ω - S.Y l t₁ ω‖ ≤ (B.C0 + B.Emax) * (t₂ - t₁) := by
    rw [hY_diff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (C := B.C0 + B.Emax) (f := fun u => S.U l u ω) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact hU_abs u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  exact ⟨hY_bound, hU_bound⟩

set_option maxHeartbeats 4000000 in
/-- **Step 4 window transfer theorem**: for all sufficiently large `N`, `ProbeWindowTransferAt`
holds with an explicit constant `Cwin` depending only on `B, k_star, Cconc`. -/
theorem uniform_transfer
    (B : VlasovBackground) (k_star : ℕ)
    (Cnet Ccard Cconc : ℝ)
    (hCnet : 0 < Cnet) (_hCcard : 0 < Ccard) (hCconc : 0 < Cconc) :
    ∃ Cwin : ℝ, 0 < Cwin ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 20 → ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      ProbeWindowTransferAt.{u} B k_star γ N Cnet Ccard Cconc Cwin := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := probeSingleBounds_of_isProbeMember B k_star
  let Cgm : ℝ := TestGroup.gmConst k_star 1 B.C0 B.Emax
  have hCgm_pos : 0 < Cgm := by
    unfold Cgm TestGroup.gmConst
    have h1 : 0 ≤ (k_star : ℝ) := by positivity
    have hC0 : 0 < B.C0 := by linarith [B.hC0]
    have hE : 0 ≤ B.Emax := B.hEmax
    positivity
  let CgmV : ℝ := (k_star : ℝ) * Cgm ^ 2
  have hCgmV_nn : 0 ≤ CgmV := by positivity
  let Cwin : ℝ := max (32 * Cconc) (max (16 * Cconc * Cs + 8 * Cconc + 2)
    (32 * Cconc * Cs + 5 * Cconc + B.L0 + 3))
  have hCwin_pos : 0 < Cwin := lt_of_lt_of_le (by positivity : 0 < 32 * Cconc) (le_max_left _ _)
  refine ⟨Cwin,hCwin_pos,?_⟩
  intro γ hγ0 hγ1
  -- Asymptotic threshold `N1` ensuring all small-step and scale comparisons hold for `N ≥ N1`.
  -- Key inequalities for `N ≥ N1` and `N^(-1/2+γ) ≤ R ≤ N^(-1/2+2γ)`:
  --   (1) `N ≥ 256`, `1 ≤ probeLog N`
  --   (2) `timeGridPoint N 1 = N⁻²⁰ ≤ B.T` and `2 * N⁻²⁰ ≤ probeH N`
  --   (3) `4 * R ≤ 1` and `(Cnet + 3) * R * L² ≤ √R / 4` and `R * L ≤ 1`
  --   (4) `(Cgm + B.C0 + B.Emax + 1) * N⁻²⁰ ≤ R / 4`
  --   (5) `(Cgm * N + B.Emax) * N⁻²⁰ ≤ √R / 4`
  --   (6) `2 * N⁻²⁰ * (R⁻³ + R⁻² + B.Emax) ≤ R * probeH N` (covers all tiny-sliver integrals!)
  -- All of (1)-(6) follow from `log N` growing slower than any positive power of `N`
  -- (`isLittleO_log_rpow_atTop`).
  have hN1_ex : ∃ N1 : ℕ, 256 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
      let Nr : ℝ := (N : ℝ)
      let L : ℝ := probeLog N
      let h : ℝ := probeH N
      1 ≤ L ∧
      timeGridPoint N 1 ≤ B.T ∧
      2 * timeGridStep N ≤ h ∧
      ∀ R : ℝ, Nr ^ (-(1 / 2 : ℝ) + γ) ≤ R → R ≤ Nr ^ (-(1 / 2 : ℝ) + 2 * γ) →
        4 * R ≤ 1 ∧
        (Cnet + 3) * R * L ^ 2 ≤ Real.sqrt R / 4 ∧
        R * L ≤ 1 ∧
        (Cgm + B.C0 + B.Emax + 1) * timeGridStep N ≤ R / 4 ∧
        (CgmV * Nr + B.Emax) * timeGridStep N ≤ Real.sqrt R / 4 ∧
        2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) ≤ R * h := by
    -- Show each condition holds eventually as `N → ∞`, then intersect.
    have hev_L : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ probeLog N := by
      filter_upwards [Filter.eventually_ge_atTop 256] with N hN
      have hExp : Real.exp 1 < (N : ℝ) := by
        have := Real.exp_one_lt_d9
        have hN' : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact le_of_lt ((Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).mpr hExp)
    have hev_stepT : ∀ᶠ N : ℕ in Filter.atTop, timeGridPoint N 1 ≤ B.T := by
      have ht : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(20 : ℝ)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds B.hT)] with N hN
      have h1 : timeGridPoint N 1 = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridPoint timeGridStep; simp
      rw [h1]; exact hN.le
    have hev_log_pow : ∀ (p : ℝ), 0 < p → ∀ (K : ℝ),
        ∀ᶠ N : ℕ in Filter.atTop, K * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ p := by
      intro p hp K
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (p / 2)) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_pos_of_pos] using (isLittleO_log_rpow_atTop (by positivity : 0 < p / 2)).tendsto_div_nhds_zero
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have hKpos : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hε : 0 < (Real.sqrt (max K 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hKpos)
      filter_upwards [h2.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 3] with N hN hN3
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hle : Real.log (N : ℝ) ≤ (Real.sqrt (max K 1))⁻¹ * (N : ℝ) ^ (p / 2) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hN.le
      have hsq := pow_le_pow_left₀ hlog_nn hle 2
      rw [mul_pow, inv_pow, Real.sq_sqrt hKpos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (p / 2)) 2, ← Real.rpow_mul hNpos.le] at hsq
      have hpow : (p / 2) * (2 : ℕ) = p := by push_cast; ring
      rw [hpow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hKpos.le
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul] at hmul
      exact (mul_le_mul_of_nonneg_right (le_max_left K 1) (sq_nonneg _)).trans hmul
    have hev_2step : ∀ᶠ N : ℕ in Filter.atTop, 2 * timeGridStep N ≤ probeH N := by
      filter_upwards [hev_log_pow 18 (by norm_num) 2, hev_L, Filter.eventually_ge_atTop 256] with N hN hLge1 hN256
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hLge1
      have hLpow : (probeLog N) ^ (4 / 5 : ℝ) ≤ (probeLog N) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num : (4 / 5 : ℝ) ≤ 2)
        simpa [Real.rpow_two] using h
      have h2L : 2 * (probeLog N) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ 20 := by
        have h1 : (N : ℝ) ^ (18 : ℝ) ≤ (N : ℝ) ^ (20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        calc 2 * (probeLog N) ^ (4 / 5 : ℝ) ≤ 2 * (probeLog N) ^ 2 :=
              mul_le_mul_of_nonneg_left hLpow (by norm_num)
          _ ≤ (N : ℝ) ^ (18 : ℝ) := hN
          _ ≤ (N : ℝ) ^ (20 : ℝ) := h1
          _ = (N : ℝ) ^ 20 := by norm_cast
      unfold timeGridStep probeH
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hNpos 20)]
      calc (2 : ℝ) = (2 * (probeLog N) ^ (4 / 5 : ℝ)) * ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ := by
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hLpos _)]
        _ ≤ (N : ℝ) ^ 20 * ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = ((probeLog N) ^ (4 / 5 : ℝ))⁻¹ * (N : ℝ) ^ 20 := mul_comm _ _
    have hev_4R : ∀ᶠ N : ℕ in Filter.atTop, 4 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) ≤ 1 := by
      have hp : 0 < (1 / 2 : ℝ) - 2 * γ := by linarith
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) Filter.atTop (nhds 0) := by
        have hfun : (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) =
            (fun x : ℝ => x ^ (-((1 / 2 : ℝ) - 2 * γ))) ∘ (Nat.cast : ℕ → ℝ) := by
          funext N; simp only [Function.comp_apply]; congr 1; ring
        rw [hfun]
        exact (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hN
      linarith
    have hev_vel : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (Cnet + 3) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - γ) :=
      hev_log_pow ((1 / 4 : ℝ) - γ) (by linarith) (4 * (Cnet + 3))
    have hev_RL : ∀ᶠ N : ℕ in Filter.atTop,
        1 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * γ) :=
      hev_log_pow ((1 / 2 : ℝ) - 2 * γ) (by linarith) 1
    have hev_eta : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (Cgm + B.C0 + B.Emax + 1) ≤ (N : ℝ) ^ (19 : ℝ) := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (19 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (Filter.eventually_ge_atTop _)
    have hev_vtail : ∀ᶠ N : ℕ in Filter.atTop,
        4 * (CgmV + B.Emax) ≤ (N : ℝ) ^ (18 : ℝ) := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (18 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (Filter.eventually_ge_atTop _)
    have hev_sliver : ∀ᶠ N : ℕ in Filter.atTop,
        2 * (2 + B.Emax) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (17 : ℝ) :=
      hev_log_pow 17 (by norm_num) (2 * (2 + B.Emax))
    have hall := (((((((hev_L.and hev_stepT).and hev_2step).and hev_4R).and hev_vel).and hev_RL).and
      ((hev_eta.and hev_vtail).and hev_sliver)).and (Filter.eventually_ge_atTop 256))
    rcases Filter.eventually_atTop.mp hall with ⟨N1, hN1⟩
    refine ⟨max N1 256, le_max_right _ _, fun N hN => ?_⟩
    have hN' : N1 ≤ N := (le_max_left _ _).trans hN
    obtain ⟨⟨⟨⟨⟨⟨⟨hL, hstepT⟩, h2step⟩, h4R⟩, hvel⟩, hRL⟩, ⟨⟨heta, hvtail⟩, hsliver⟩⟩, hN256⟩ := hN1 N hN'
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hL
    refine ⟨hL, hstepT, h2step, fun R hRlo hRhi => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hRlo
    have h4R_le : 4 * R ≤ 1 := by linarith
    have hRle1 : R ≤ 1 := by linarith
    refine ⟨h4R_le, ?_, ?_, ?_, ?_, ?_⟩
    · -- `(Cnet + 3) * R * L² ≤ √R / 4`
      have hsqrt_le : Real.sqrt R ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) := by
        calc Real.sqrt R ≤ Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) := Real.sqrt_le_sqrt hRhi
          _ = ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ = (N : ℝ) ^ ((-(1 / 2 : ℝ) + 2 * γ) * (1 / 2 : ℝ)) := (Real.rpow_mul hNpos.le _ _).symm
          _ = (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) := by congr 1; ring
      have h1 : 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2 ≤ 1 := by
        calc 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2
            = (4 * (Cnet + 3) * (Real.log (N : ℝ)) ^ 2) * Real.sqrt R := by ring
          _ ≤ (N : ℝ) ^ ((1 / 4 : ℝ) - γ) * (N : ℝ) ^ (-(1 / 4 : ℝ) + γ) :=
              mul_le_mul hvel hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = (N : ℝ) ^ (((1 / 4 : ℝ) - γ) + (-(1 / 4 : ℝ) + γ)) := (Real.rpow_add hNpos _ _).symm
          _ = 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg R)
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hRpos.le
      have h3 : 4 * (Cnet + 3) * R * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt R := by
        calc 4 * (Cnet + 3) * R * (Real.log (N : ℝ)) ^ 2
            = 4 * (Cnet + 3) * (Real.sqrt R * Real.sqrt R) * (Real.log (N : ℝ)) ^ 2 := by rw [hsq]
          _ = 4 * (Cnet + 3) * Real.sqrt R * (Real.log (N : ℝ)) ^ 2 * Real.sqrt R := by ring
          _ ≤ 1 * Real.sqrt R := h2
          _ = Real.sqrt R := one_mul _
      unfold probeLog
      linarith
    · -- `R * L ≤ 1`
      have hLleL2 : probeLog N ≤ (Real.log (N : ℝ)) ^ 2 := by
        have hL' : 1 ≤ Real.log (N : ℝ) := hL
        unfold probeLog; nlinarith
      calc R * probeLog N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul hRhi hLleL2 hLpos.le (by positivity)
        _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * γ) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (N : ℝ) ^ ((-(1 / 2 : ℝ) + 2 * γ) + ((1 / 2 : ℝ) - 2 * γ)) := (Real.rpow_add hNpos _ _).symm
        _ = 1 := by norm_num
    · -- `(Cgm + B.C0 + B.Emax + 1) * N⁻²⁰ ≤ R / 4`
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hstep_le : timeGridStep N * (N : ℝ) ^ (19 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
        rw [hstep_rpow, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      have h1 : 4 * (Cgm + B.C0 + B.Emax + 1) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
        calc 4 * (Cgm + B.C0 + B.Emax + 1) * timeGridStep N
            ≤ (N : ℝ) ^ (19 : ℝ) * timeGridStep N :=
              mul_le_mul_of_nonneg_right heta (by unfold timeGridStep; positivity)
          _ = timeGridStep N * (N : ℝ) ^ (19 : ℝ) := mul_comm _ _
          _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := hstep_le
      linarith
    · -- `(Cgm * N + B.Emax) * N⁻²⁰ ≤ √R / 4`
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hsqrt_ge : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt R := by
        have hlo : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R :=
          (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hRlo
        calc (N : ℝ) ^ (-(1 / 4 : ℝ))
            = ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          _ = Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) := (Real.sqrt_eq_rpow _).symm
          _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hlo
      have h1 : 4 * (CgmV * (N : ℝ) + B.Emax) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hle1 : CgmV * (N : ℝ) + B.Emax ≤ (CgmV + B.Emax) * (N : ℝ) := by
          nlinarith [B.hEmax]
        have h2 : 4 * (CgmV * (N : ℝ) + B.Emax) * timeGridStep N ≤
            (N : ℝ) ^ (18 : ℝ) * (N : ℝ) * timeGridStep N := by
          have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
          have : 4 * (CgmV * (N : ℝ) + B.Emax) ≤ (N : ℝ) ^ (18 : ℝ) * (N : ℝ) := by
            calc 4 * (CgmV * (N : ℝ) + B.Emax) ≤ (4 * (CgmV + B.Emax)) * (N : ℝ) := by linarith
              _ ≤ (N : ℝ) ^ (18 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hvtail hNpos.le
          exact mul_le_mul_of_nonneg_right this hstep_nn
        have h3 : (N : ℝ) ^ (18 : ℝ) * (N : ℝ) * timeGridStep N ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [hstep_rpow, show (N : ℝ) ^ (18 : ℝ) * (N : ℝ) = (N : ℝ) ^ (19 : ℝ) by
            rw [← Real.rpow_add_one (ne_of_gt hNpos)]; norm_num]
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        exact h2.trans h3
      linarith
    · -- `2 * N⁻²⁰ * (R⁻³ + R⁻² + B.Emax) ≤ R * probeH N`
      have hE_nn : 0 ≤ B.Emax := B.hEmax
      have hstep_rpow : timeGridStep N = (N : ℝ) ^ (-(20 : ℝ)) := by
        unfold timeGridStep; rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]; norm_num
      have hRlo_half : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R :=
        (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hRlo
      have hRinv : R⁻¹ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h := inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hRlo_half
        rwa [← Real.rpow_neg hNpos.le, neg_neg] at h
      have hRinv4 : (R ^ 4)⁻¹ ≤ (N : ℝ) ^ (2 : ℝ) := by
        rw [← inv_pow]
        calc (R⁻¹) ^ 4 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hRinv 4
          _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hsum_le : (R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax ≤ (2 + B.Emax) * (R ^ 3)⁻¹ := by
        have h1 : (1 : ℝ) ≤ (R ^ 3)⁻¹ := by
          rw [one_le_inv₀ (pow_pos hRpos 3)]; exact pow_le_one₀ hRpos.le hRle1
        have h2 : (R ^ 2)⁻¹ ≤ (R ^ 3)⁻¹ :=
          inv_anti₀ (pow_pos hRpos 3) (by rw [pow_succ]; nlinarith [sq_nonneg R])
        nlinarith [B.hEmax]
      have hdiv_le : 2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) / R ≤
          2 * (2 + B.Emax) * timeGridStep N * (N : ℝ) ^ (2 : ℝ) := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have h1 : 2 * timeGridStep N * ((R ^ 3)⁻¹ + (R ^ 2)⁻¹ + B.Emax) / R ≤
            2 * timeGridStep N * ((2 + B.Emax) * (R ^ 3)⁻¹) / R := by
          gcongr
        have h2 : 2 * timeGridStep N * ((2 + B.Emax) * (R ^ 3)⁻¹) / R =
            2 * (2 + B.Emax) * timeGridStep N * (R ^ 4)⁻¹ := by
          field_simp [ne_of_gt hRpos]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hRinv4 (by positivity))
      have hLpow : (probeLog N) ^ (4 / 5 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4 / 5 : ℝ) ≤ 2)
        simpa [Real.rpow_two, probeLog] using h
      have hbound_h : 2 * (2 + B.Emax) * timeGridStep N * (N : ℝ) ^ (2 : ℝ) ≤ probeH N := by
        rw [hstep_rpow]
        unfold probeH
        rw [Real.rpow_neg hLpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have hpow18 : (N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (-(18 : ℝ)) := by
          rw [← Real.rpow_add hNpos]; norm_num
        calc 2 * (2 + B.Emax) * (N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ) * (probeLog N) ^ (4 / 5 : ℝ)
            = (2 * (2 + B.Emax) * (probeLog N) ^ (4 / 5 : ℝ)) * ((N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (2 : ℝ)) := by ring
          _ ≤ (2 * (2 + B.Emax) * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) ^ (-(18 : ℝ)) := by
              rw [hpow18]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hLpow (by positivity)) (by positivity)
          _ ≤ (N : ℝ) ^ (17 : ℝ) * (N : ℝ) ^ (-(18 : ℝ)) :=
              mul_le_mul_of_nonneg_right hsliver (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      exact (div_le_iff₀ hRpos).mp (hdiv_le.trans hbound_h) |>.trans_eq (mul_comm _ _)
  rcases hN1_ex with ⟨N1, hN1_256, hN1⟩
  refine ⟨N1, fun N hN hN3 Ω _ S m hm R hR PN ω hgood hsupp r s hs0 hsT k TG i hIs => ?_⟩
  obtain ⟨hL1, hstepT, h2step, hscale⟩ := hN1 N hN
  obtain ⟨h4R, hvel_R, hRL1, heta_R, hvtail_R, hsliver_R⟩ := hscale (R r) (hR r).1 (hR r).2
  have hN256 : 256 ≤ N := hN1_256.trans hN
  have hN1_le : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hRpos : 0 < R r := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hR r).1
  have hRle1 : R r ≤ 1 := by linarith
  have hRlo_half : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R r :=
    (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans (hR r).1
  have hLpos : 0 < probeLog N := lt_of_lt_of_le one_pos hL1
  have hhpos : 0 < probeH N := probeH_pos (by omega : 1 < N)
  have hEmax_nn : 0 ≤ B.Emax := B.hEmax
  have hC0_pos : 0 < B.C0 := by linarith [B.hC0]
  have hIs0 : IsProbeMember B N k_star (R r) s TG i := hIs
  rcases hIs with ⟨hk, hnet⟩
  simp only [IsNetGroup] at hnet
  rcases hnet with ⟨hTN, hTt, hTL0, hTC0, hTEmax, hTG1, hTcls, hTF, hTg⟩
  have hgm := TG.apriori_bounds hk
  have hCgm_eq : TestGroup.gmConst k_star TG.G TG.C₀ TG.Emax = Cgm := by
    simp [Cgm, hTG1, hTC0, hTEmax]
  rw [hCgm_eq] at hgm
  -- Uniform position/velocity Lipschitz bounds for `TG.x i` and `TG.v i` on `[0, s]`.
  have hX_lip : ∀ t₁ t₂ : ℝ, t₁ ∈ TG.J → t₂ ∈ TG.J → t₁ ≤ t₂ →
      ‖TG.x i t₂ - TG.x i t₁‖ ≤ Cgm * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₂ hle
    rw [TG.hx_int i t₁ ht₁ t₂ ht₂]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := Cgm)
      (f := TG.v i) fun u hu => by
        rw [uIoc_of_le hle] at hu
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hgm.1 i u ⟨ht₁.1.trans hu.1.le, hu.2.trans ht₂.2⟩)
    simpa [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm] using h
  have hV_lip : ∀ t₁ t₂ : ℝ, t₁ ∈ TG.J → t₂ ∈ TG.J → t₁ ≤ t₂ →
      ‖TG.v i t₂ - TG.v i t₁‖ ≤ (CgmV * (N : ℝ) + B.Emax) * (t₂ - t₁) + 2 * (R r * (Real.log (N : ℝ)) ^ 2) := by
    intro t₁ t₂ ht₁ ht₂ hle
    have h := TG.probe_norm_v_sub_le_of_g_bound hk i ht₁ ht₂ hle
      (by positivity : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2) (fun t ht => hTg i t ht)
    simpa [hTN, hTG1, hTC0, hTEmax, CgmV, Cgm] using h
  -- Now prove `probeWindowBounds` for an arbitrary closed interval `J' = Icc a b ⊆ [0, s]` of length ≤ `probeH N`.
  intro J' ⟨a, b, ha0, hab, hbs, hlen, hJ'eq⟩
  subst hJ'eq
  have hX_cont : ContinuousOn (TG.x i) (Icc a b) := by
    have h : ContinuousOn (TG.x i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
    exact h.mono (Icc_subset_Icc ha0 hbs)
  have hX'_cont : ContinuousOn (TG.v i) (Icc a b) := by
    have h : ContinuousOn (TG.v i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
    exact h.mono (Icc_subset_Icc ha0 hbs)
  have hsubT : Icc a b ⊆ Icc 0 B.T := Icc_subset_Icc ha0 (hbs.trans hsT)
  -- Helper: tiny-interval bound for any `[u, v] ⊆ [a, b]` with `v - u ≤ 2 * timeGridStep N`.
  have htiny_bounds : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v - u ≤ 2 * timeGridStep N →
      (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2) ≤ probeH N ∧
      (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3) ≤ probeLog N * probeH N ∧
      ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
        ∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ R r * probeLog N * probeH N := by
    intro u v hau huv hvb hvu_len
    have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
    have huv_T : Icc u v ⊆ Icc 0 B.T := huv_sub.trans hsubT
    have hpt : ∀ l : Fin N,
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2 ≤
          (v - u) * (R r ^ 2)⁻¹ ∧
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3 ≤
          (v - u) * (R r ^ 3)⁻¹ ∧
        ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ ≤
          (v - u) * (R r ^ 2)⁻¹ := fun l =>
      probe_trivial_integral_bounds B hRpos huv (hX_cont.mono huv_sub) (hX'_cont.mono huv_sub)
        ((S.continuousOn_Y l ω).mono huv_T) ((S.continuousOn_U l ω).mono huv_T)
    have h2 : (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 2) ≤ (v - u) * (R r ^ 2)⁻¹ := by
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).1) (inv_nonneg.mpr hNpos.le)
        _ = (v - u) * (R r ^ 2)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have h3 : (N : ℝ)⁻¹ * (∑ l : Fin N, probeSingularIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) 3) ≤ (v - u) * (R r ^ 3)⁻¹ := by
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).2.1) (inv_nonneg.mpr hNpos.le)
        _ = (v - u) * (R r ^ 3)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
    have hF : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
        (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
        ∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by
      have h1 : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
          (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v))‖ ≤ (v - u) * (R r ^ 2)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, _‖
            ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖probeFieldIntegral (TG.x i) (TG.v i)
                (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hpt l).2.2) (inv_nonneg.mpr hNpos.le)
          _ = (v - u) * (R r ^ 2)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
      have hE : ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ ≤ (v - u) * B.Emax := by
        have hEcont : ContinuousOn (fun t => B.E t (TG.x i t)) (Icc u v) :=
          B.hE_cont.comp (continuousOn_id.prodMk (hX_cont.mono huv_sub)) (fun t ht => ⟨huv_T ht, trivial⟩)
        calc ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖
            ≤ ∫ t in Icc u v, ‖B.E t (TG.x i t)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ _t in Icc u v, B.Emax ∂volume :=
              setIntegral_mono_on (hEcont.integrableOn_compact isCompact_Icc).norm
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                (fun t ht => B.hE_bound t (huv_T ht) _)
          _ = (v - u) * B.Emax := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
      calc ‖_ - _‖ ≤ ‖(N : ℝ)⁻¹ • ∑ l : Fin N, _‖ + ‖∫ t in Icc u v, B.E t (TG.x i t) ∂volume‖ :=
            norm_sub_le _ _
        _ ≤ (v - u) * (R r ^ 2)⁻¹ + (v - u) * B.Emax := add_le_add h1 hE
        _ = (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by ring
    refine ⟨?_, ?_, ?_⟩
    · have hle : (v - u) * (R r ^ 2)⁻¹ ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 2)⁻¹ ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [B.hEmax, inv_nonneg.mpr (pow_nonneg hRpos.le 3)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ probeH N := by nlinarith
      exact h2.trans (hle.trans (hsliver_R.trans hRh))
    · have hle : (v - u) * (R r ^ 3)⁻¹ ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 3)⁻¹ ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [B.hEmax, inv_nonneg.mpr (pow_nonneg hRpos.le 2)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ probeLog N * probeH N := by
        have : R r ≤ probeLog N := hRle1.trans hL1
        exact mul_le_mul_of_nonneg_right this hhpos.le
      exact h3.trans (hle.trans (hsliver_R.trans hRh))
    · have hle : (v - u) * ((R r ^ 2)⁻¹ + B.Emax) ≤ 2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) := by
        have h1 : (R r ^ 2)⁻¹ + B.Emax ≤ (R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax := by linarith [inv_nonneg.mpr (pow_nonneg hRpos.le 3)]
        exact mul_le_mul hvu_len h1 (by positivity) (by unfold timeGridStep; positivity)
      have hRh : R r * probeH N ≤ R r * probeLog N * probeH N := by
        have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hRpos.le hhpos.le)
        linarith
      exact hF.trans (hle.trans (hsliver_R.trans hRh))
  -- Round `s` down to the nearest grid point `timeGridPoint N j ≤ s < timeGridPoint N (j + 1)`.
  obtain ⟨j, hj_le, hj_lt⟩ := exists_timeGridPoint_le N hN1_le hs0
  have hjT : timeGridPoint N j ≤ B.T := hj_le.trans hsT
  by_cases hj0 : j = 0
  · -- Small-`s` case: `s < timeGridPoint N 1 = N⁻²⁰`.
    subst hj0
    have hs_lt : s < timeGridStep N := by
      simpa [timeGridPoint] using hj_lt
    have hba_tiny : b - a ≤ 2 * timeGridStep N := by
      have : b - a ≤ s := by linarith
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      linarith
    obtain ⟨ht2, ht3, htF⟩ := htiny_bounds a b le_rfl hab le_rfl hba_tiny
    -- Hit count via 1-particle background characteristic `TG1` on `[0, timeGridPoint N 1]`.
    have h1_le_kstar : 1 ≤ k_star := by have := i.isLt; omega
    let z₀ : PhasePoint := (TG.x i 0, TG.v i 0)
    have hz₀ : ‖z₀.1‖ + ‖z₀.2‖ ≤ B.C0 := by rw [← hTC0]; exact TG.hinit_xv i
    have hs1_nn : 0 ≤ timeGridPoint N 1 := by unfold timeGridPoint timeGridStep; positivity
    let TG1 := singleParticleTestGroup B N hN3 (timeGridPoint N 1) hs1_nn hstepT z₀ hz₀
    have hTG1_net := singleParticleTestGroup_isNetGroup B N hN3 (R r) (timeGridPoint N 1) hRpos hs1_nn hstepT z₀ hz₀
    obtain ⟨q, _, hqx, hqv⟩ := PN.cover r 1 1 le_rfl hstepT h1_le_kstar TG1.cls TG1 hTG1_net
    let Xs := (PN.reps r 1 1 q).x 0
    let Xs' := (PN.reps r 1 1 q).v 0
    have hqx0 : ‖TG.x i 0 - Xs 0‖ ≤ R r / 10 := by
      have h := hqx 0 0 ⟨le_rfl, hs1_nn⟩
      simpa [TG1, singleParticleTestGroup, B.Phi_zero, z₀, Xs] using h
    have hqv0 : ‖TG.v i 0 - Xs' 0‖ ≤ Cnet * R r * (Real.log (N : ℝ)) ^ 2 := by
      have h := hqv 0 0 ⟨le_rfl, hs1_nn⟩
      simpa [TG1, singleParticleTestGroup, B.Phi_zero, z₀, Xs'] using h
    have hgood0 := hgood r 1 le_rfl hstepT 1 h1_le_kstar q 0 0 1 (by omega) le_rfl (by
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      simpa using (by linarith : timeGridStep N ≤ 2 * probeH N))
    have hhits_sub : probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b) ⊆
        probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
          (Icc (timeGridPoint N 0) (timeGridPoint N 1)) := by
      intro l hl
      unfold probeHits at hl ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rcases hl with ⟨t, ht, hhit⟩
      have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
      have ht0_le : 0 ≤ t := ha0.trans ht.1
      have ht_le_step : t ≤ timeGridStep N := (ht.2.trans hbs).trans hs_lt.le
      have hX_t0 : ‖TG.x i t - TG.x i 0‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have h1 := hX_lip 0 t TG.zero_mem_J htJ ht0_le
        rw [sub_zero] at h1
        have h2 : Cgm * t ≤ Cgm * timeGridStep N := mul_le_mul_of_nonneg_left ht_le_step hCgm_pos.le
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
        nlinarith [B.hEmax]
      have hY_t0 := characteristic_lip_on_Icc B S ω l (hsupp l) ⟨le_rfl, B.hT.le⟩
        ⟨ht0_le, (ht.2.trans hbs).trans hsT⟩ ht0_le
      have hY_le : ‖S.Y l t ω - S.Y l 0 ω‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        nlinarith [hY_t0.1, hCgm_pos]
      have hU_le : ‖S.U l t ω - S.U l 0 ω‖ ≤ (Cgm + B.C0 + B.Emax + 1) * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
        nlinarith [hY_t0.2, hCgm_pos]
      have hV_le : ‖Xs' 0 - TG.v i t‖ ≤ Real.sqrt (R r) := by
        have h1 := hV_lip 0 t TG.zero_mem_J htJ ht0_le
        rw [sub_zero] at h1
        have h2 : (CgmV * (N : ℝ) + B.Emax) * t ≤ (CgmV * (N : ℝ) + B.Emax) * timeGridStep N :=
          mul_le_mul_of_nonneg_left ht_le_step (by positivity)
        have htri : ‖Xs' 0 - TG.v i t‖ ≤ ‖TG.v i 0 - Xs' 0‖ + ‖TG.v i t - TG.v i 0‖ := by
          have : Xs' 0 - TG.v i t = -(TG.v i 0 - Xs' 0) - (TG.v i t - TG.v i 0) := by abel
          rw [this]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
        have hL2_nn : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 := by positivity
        have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
        nlinarith [hvel', hvtail_R, hqv0]
      have hhit0 := probeHit_imp_scale_four_tail (R := R r) (η := (Cgm + B.C0 + B.Emax + 1) * timeGridStep N)
        hRpos h4R (by unfold timeGridStep; positivity) heta_R
        (X := TG.x i) (X' := TG.v i) (Xs := Xs) (Xs' := Xs')
        (Y := fun u => S.Y l u ω) (U := fun u => S.U l u ω) (t := t) (s' := 0)
        (by rw [norm_sub_rev]; exact hqx0) hX_t0 hY_le hV_le hU_le hhit
      exact ⟨0, ⟨by simp [timeGridPoint], hs1_nn⟩, hhit0⟩
    have hcard_le : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
        Cwin * (N : ℝ) * R r ^ 2 * probeH N := by
      have h1 : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
          ((probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r)
            (Icc (timeGridPoint N 0) (timeGridPoint N 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hhits_sub
      have h2 := h1.trans hgood0.2.1
      have hC_ge : 16 * Cconc ≤ Cwin := (by linarith : 16 * Cconc ≤ 32 * Cconc).trans (le_max_left _ _)
      have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
      rw [hcalc] at h2
      exact h2.trans (by gcongr)
    have hCwin_ge1 : 1 ≤ Cwin :=
      (by have : 0 < 16 * Cconc * Cs := (by positivity); linarith :
          (1 : ℝ) ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    refine ⟨hcard_le, ht2.trans (by nlinarith), ht3.trans (by nlinarith [mul_nonneg hLpos.le hhpos.le]),
      htF.trans (by nlinarith [mul_nonneg (mul_nonneg hRpos.le hLpos.le) hhpos.le])⟩
  · -- Main case: `1 ≤ j`, so `s' = timeGridPoint N j ≤ s < timeGridPoint N (j + 1)`.
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    let s' : ℝ := timeGridPoint N j
    have hs'0 : 0 ≤ s' := by unfold s' timeGridPoint timeGridStep; positivity
    have hs'_le_s : s' ≤ s := hj_le
    have hs_sub_s' : s - s' ≤ timeGridStep N := by
      have h : timeGridPoint N (j + 1) = s' + timeGridStep N := by
        unfold s' timeGridPoint; push_cast; ring
      linarith
    have hs'_pos : 0 < s' := by
      have h1 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold s' timeGridPoint timeGridStep; positivity
    -- Restrict `TG` to `[0, s']` and cover by net representative `q`.
    let TG' := TG.restrictPrefix s' hs'0 (by rwa [hTt])
    have hTG'_net : IsNetGroup B.E B.L0 B.C0 B.Emax (R r * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s' TG'.cls TG' := by
      refine ⟨hTN, rfl, hTL0, hTC0, hTEmax, hTG1, rfl, hTF, fun p t ht => ?_⟩
      exact hTg p t ⟨by rw [TG.ht₀]; exact ht.1, ht.2.trans (by rwa [hTt])⟩
    obtain ⟨q, _, hqx, hqv⟩ := PN.cover r j k hj1 hjT hk TG'.cls TG' hTG'_net
    let Rep := PN.reps r j k q
    let Xs := Rep.x i
    let Xs' := Rep.v i
    have hqx_i : ∀ t ∈ Icc 0 s', ‖TG.x i t - Xs t‖ ≤ R r / 10 := hqx i
    have hqv_i : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Cnet * R r * (Real.log (N : ℝ)) ^ 2 := hqv i
    have hqv_sqrt4 : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Real.sqrt (R r) / 4 := fun t ht =>
      (hqv_i t ht).trans (by
        have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
        nlinarith [hvel', show 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 by positivity])
    have hqv_sqrt : ∀ t ∈ Icc 0 s', ‖TG.v i t - Xs' t‖ ≤ Real.sqrt (R r) := fun t ht =>
      (hqv_sqrt4 t ht).trans (by linarith [Real.sqrt_nonneg (R r)])
    -- Bound 1: Hit count on `Icc a b` (using `probeHits_card_le_of_grid` or `_tail`).
    have hcard_le : ((probeHits (TG.x i) (TG.v i) (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (R r) (Icc a b)).card : ℝ) ≤
        Cwin * (N : ℝ) * R r ^ 2 * probeH N := by
      have hC_ge : 16 * Cconc ≤ Cwin := (by linarith : 16 * Cconc ≤ 32 * Cconc).trans (le_max_left _ _)
      by_cases hbs' : b ≤ s'
      · have h1 := probeHits_card_le_of_grid B PN S ω hgood hN1_le h2step r j k hj1 hjT hk q i
          hRpos a b ha0 hab hbs' hlen hqx_i hqv_sqrt
        have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
        rw [hcalc] at h1
        exact h1.trans (by gcongr)
      · push Not at hbs'
        have h1 := probeHits_card_le_of_grid_tail B PN S ω hgood hN1_le h2step r j k hj1 hjT hk q i
          hRpos h4R a b ha0 hab hbs' hlen hqx_i hqv_sqrt
          ((Cgm + B.C0 + B.Emax + 1) * timeGridStep N) (by unfold timeGridStep; positivity) heta_R
          (fun t ht htgt => by
            have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
            have hs'J : s' ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨hs'0, hs'_le_s⟩
            have h := hX_lip s' t hs'J htJ htgt.le
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
            nlinarith [B.hEmax, hCgm_pos])
          (fun l t ht htgt => by
            have h := (characteristic_lip_on_Icc B S ω l (hsupp l) ⟨hs'0, hjT⟩
              ⟨ha0.trans ht.1, (ht.2.trans hbs).trans hsT⟩ htgt.le).1
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            nlinarith [hCgm_pos])
          (fun l t ht htgt => by
            have h := (characteristic_lip_on_Icc B S ω l (hsupp l) ⟨hs'0, hjT⟩
              ⟨ha0.trans ht.1, (ht.2.trans hbs).trans hsT⟩ htgt.le).2
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
            have hC0_nn : 0 ≤ B.C0 := by linarith [B.hC0]
            nlinarith [hCgm_pos])
          (fun t ht htgt => by
            have htJ : t ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨ha0.trans ht.1, ht.2.trans hbs⟩
            have hs'J : s' ∈ TG.J := by rw [GroupSystem.J, TG.ht₀, hTt]; exact ⟨hs'0, hs'_le_s⟩
            have hv1 := hV_lip s' t hs'J htJ htgt.le
            have hdt : t - s' ≤ timeGridStep N := by linarith [ht.2.trans hbs]
            have hv2 : (CgmV * (N : ℝ) + B.Emax) * (t - s') ≤ (CgmV * (N : ℝ) + B.Emax) * timeGridStep N :=
              mul_le_mul_of_nonneg_left hdt (by positivity)
            have htri : ‖Xs' s' - TG.v i t‖ ≤ ‖TG.v i s' - Xs' s'‖ + ‖TG.v i t - TG.v i s'‖ := by
              have : Xs' s' - TG.v i t = -(TG.v i s' - Xs' s') - (TG.v i t - TG.v i s') := by abel
              rw [this]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
            have hL2_nn : 0 ≤ R r * (Real.log (N : ℝ)) ^ 2 := by positivity
            have hvel' : (Cnet + 3) * R r * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (R r) / 4 := hvel_R
            nlinarith [hvel', hvtail_R, hqv_i s' ⟨hs'0, le_rfl⟩])
        have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
        rw [hcalc] at h1
        exact h1.trans (by gcongr)
    -- For the 3 integral bounds: if `s' ≤ a`, the entire `[a, b]` is a tiny tail of length ≤ `N⁻²⁰`.
    by_cases hs'a : s' ≤ a
    · have hba_tiny : b - a ≤ 2 * timeGridStep N := by
        have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
        linarith
      obtain ⟨ht2, ht3, htF⟩ := htiny_bounds a b le_rfl hab le_rfl hba_tiny
      have hCwin_ge1 : 1 ≤ Cwin :=
        (by have : 0 < 16 * Cconc * Cs := (by positivity); linarith :
            (1 : ℝ) ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨hcard_le, ht2.trans (by nlinarith), ht3.trans (by nlinarith [mul_nonneg hLpos.le hhpos.le]),
        htF.trans (by nlinarith [mul_nonneg (mul_nonneg hRpos.le hLpos.le) hhpos.le])⟩
    -- Otherwise `a < s'`: split `Icc a b` at `b' := min b s'` into prefix `Icc a b' ⊆ [0, s']`
    -- and tail `Icc b' b` (length ≤ `timeGridStep N`).
    push Not at hs'a
    let b' : ℝ := min b s'
    have hab' : a ≤ b' := le_min hab hs'a.le
    have hb's' : b' ≤ s' := min_le_right _ _
    have hb'b : b' ≤ b := min_le_left _ _
    have hbb'_tiny : b - b' ≤ 2 * timeGridStep N := by
      have hstep_nn : 0 ≤ timeGridStep N := by unfold timeGridStep; positivity
      by_cases h : b ≤ s'
      · simp [b', min_eq_left h]; linarith
      · push Not at h; simp [b', min_eq_right h.le]; linarith
    obtain ⟨htail2, htail3, htailF⟩ := htiny_bounds b' b hab' hb'b le_rfl hbb'_tiny
    -- Round `Icc a b' ⊆ [0, s']` to grid interval `Icc t_ka t_kb ⊆ [0, s']`.
    obtain ⟨ka, kb, hkakb, hkbj, hka_le, hkb_ge, hgrid_len⟩ :=
      probe_exists_timeGridInterval_prefix N hN1_le j ha0 hab' hb's'
    have hgrid_len2 : ((kb - ka : ℕ) : ℝ) * timeGridStep N ≤ 2 * probeH N := by
      have hsub : timeGridPoint N kb - timeGridPoint N ka = ((kb - ka : ℕ) : ℝ) * timeGridStep N := by
        unfold timeGridPoint; rw [Nat.cast_sub hkakb]; ring
      have hb'a : b' - a ≤ probeH N := by linarith
      linarith
    have hgoodI := hgood r j hj1 hjT k hk q i ka kb hkakb hkbj hgrid_len2
    let Jg : Set ℝ := Icc (timeGridPoint N ka) (timeGridPoint N kb)
    let H4 : Finset (Fin N) := probeHits Xs Xs' (fun l t => S.Y l t ω) (fun l t => S.U l t ω) (4 * R r) Jg
    have hH4_card : (H4.card : ℝ) ≤ 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by
      have h := hgoodI.2.1
      have hcalc : Cconc * (N : ℝ) * (4 * R r) ^ 2 * probeH N = 16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N := by ring
      rwa [hcalc] at h
    -- Deterministic single bounds for `(TG, i)` on `[0, s]` and `(Rep, i)` on `[0, s']`.
    have hs_pos : 0 < s := hs'_pos.trans_le hs'_le_s
    have hsingle_TG := hCs hN256 S ω (R r) s hRpos hRle1 hs_pos hsT hRlo_half TG i hIs0
    have hRep_isMember : IsProbeMember B N k_star (R r) s' Rep i := ⟨hk, PN.isNet r j k q⟩
    have hsingle_Rep := hCs hN256 S ω (R r) s' hRpos hRle1 hs'_pos hjT hRlo_half Rep i hRep_isMember
    have hRep_t1 : Rep.t₁ = s' := (PN.isNet r j k q).2.1
    have hRep_X_cont : ContinuousOn Xs (Icc 0 s') := by
      change ContinuousOn (Rep.x i) (Icc 0 s')
      simpa [GroupSystem.J, Rep.ht₀, hRep_t1] using Rep.hx_cont i
    have hRep_X'_cont : ContinuousOn Xs' (Icc 0 s') := by
      change ContinuousOn (Rep.v i) (Icc 0 s')
      simpa [GroupSystem.J, Rep.ht₀, hRep_t1] using Rep.hv_cont i
    -- Helper: `probeSingularIntegral` on `Icc a b'` is bounded by `probeSingleBounds` for any `l`.
    have hsing_le_single_TG : ∀ (l : Fin N) (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν ≤
          probeRawIntegral (TG.x i) (fun t => S.Y l t ω)
            (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) ν := by
      intro l ν hν
      have hX_s : ContinuousOn (TG.x i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hx_cont i
      have hX'_s : ContinuousOn (TG.v i) (Icc 0 s) := by simpa [GroupSystem.J, TG.ht₀, hTt] using TG.hv_cont i
      have hY_s : ContinuousOn (fun t => S.Y l t ω) (Icc 0 s) := (S.continuousOn_Y l ω).mono (Icc_subset_Icc_right hsT)
      have hU_s : ContinuousOn (fun t => S.U l t ω) (Icc 0 s) := (S.continuousOn_U l ω).mono (Icc_subset_Icc_right hsT)
      have hd_ge : ∀ t, R r / 2 ≤ probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2 := by
        intro t; have h1 : R r ≤ probeD (R r) (TG.v i) (fun t => S.U l t ω) t := by
          unfold probeD probeB
          exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖TG.v i t - S.U l t ω‖)])
        linarith
      have hmeas_dom : MeasurableSet (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) := by
        unfold probeSingleDomain
        have hr_e := (continuousOn_probeR hX_s hY_s).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := ((continuousOn_probeD hRpos hX'_s hU_s).div_const 2).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc 0 s ∩ {t | probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2 ≤ probeR (TG.x i) (fun t => S.Y l t ω) t} =
            Icc 0 s ∩ {t | (Icc 0 s).piecewise (fun t => probeD (R r) (TG.v i) (fun t => S.U l t ω) t / 2) (fun _ => 0) t ≤
              (Icc 0 s).piecewise (probeR (TG.x i) (fun t => S.Y l t ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc 0 s <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_dom : IntegrableOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹)
          (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) volume := by
        have hcont : ContinuousOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹)
            (probeSingleDomain (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s) :=
          (((continuousOn_probeR hX_s hY_s).mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
            pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R r / 2) ((hd_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable hmeas_dom) (((R r / 2) ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem hmeas_dom] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos (by positivity) ν) (pow_le_pow_left₀ (by positivity) ((hd_ge t).trans ht.2) ν)
      refine setIntegral_mono_set hint_dom
        (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
        (Filter.Eventually.of_forall fun t ht => ?_)
      refine ⟨⟨ha0.trans ht.1.1, ht.1.2.trans (hb'b.trans hbs)⟩, ?_⟩
      exact (half_le_self (probeD_pos hRpos _ _ t).le).trans ht.2
    -- Key non-hit geometry: for `l ∉ H4` and `t ∈ Icc a b'`, BOTH `r(t) ≥ d(t)` and `r*(t) ≥ d*(t)`
    -- and `r(t) ≥ r*(t) / 2`!
    have hnonhit_geom : ∀ l : Fin N, l ∉ H4 → ∀ t ∈ Icc a b',
        probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤ probeR (TG.x i) (fun u => S.Y l u ω) t ∧
        probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t ∧
        probeR Xs (fun u => S.Y l u ω) t / 2 ≤ probeR (TG.x i) (fun u => S.Y l u ω) t ∧
        0 < probeR Xs (fun u => S.Y l u ω) t := by
      intro l hl t ht
      have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
      have ht_Jg : t ∈ Jg := ⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩
      have hnot_hit : ¬ (probeR Xs (fun u => S.Y l u ω) t ≤ 10 * probeD (4 * R r) Xs' (fun u => S.U l u ω) t) := by
        intro hhit
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨t, ht_Jg, hhit⟩⟩)
      have hrstar_gt : 10 * probeD (4 * R r) Xs' (fun u => S.U l u ω) t < probeR Xs (fun u => S.Y l u ω) t :=
        lt_of_not_ge hnot_hit
      have hd4_ge : 2 * probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeD (4 * R r) Xs' (fun u => S.U l u ω) t :=
        probeD_scale_four_ge hRpos Xs' (fun u => S.U l u ω) t
      have hd_star_pos : 0 < probeD (R r) Xs' (fun u => S.U l u ω) t := probeD_pos hRpos _ _ t
      have hd_star_geR : R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
        unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
      have hdsame := probeD_same_scale_bounds hRpos hRle1 (by positivity : 0 ≤ Real.sqrt (R r) / 4) le_rfl
        (v1 := Xs') (v2 := TG.v i) (U := fun u => S.U l u ω) t
        (by rw [norm_sub_rev]; exact hqv_sqrt4 t ht_s')
      have htri : probeR Xs (fun u => S.Y l u ω) t - R r / 10 ≤ probeR (TG.x i) (fun u => S.Y l u ω) t := by
        have h1 : ‖Xs t - S.Y l t ω‖ ≤ ‖TG.x i t - S.Y l t ω‖ + ‖TG.x i t - Xs t‖ := by
          have : Xs t - S.Y l t ω = (TG.x i t - S.Y l t ω) - (TG.x i t - Xs t) := by abel
          rw [this]; exact norm_sub_le _ _
        unfold probeR
        linarith [hqx_i t ht_s']
      refine ⟨by linarith [hdsame.2], by linarith, by linarith, by linarith⟩
    -- Helper: split `probeSingularIntegral` over `Icc a b` into `Icc a b'` + `Icc b' b`.
    have hsing_split : ∀ (l : Fin N) (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) ν ≤
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν +
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) ν := by
      intro l ν hν
      let S_cut : Set ℝ := {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤ probeR (TG.x i) (fun u => S.Y l u ω) t}
      have hunion : Icc a b ∩ S_cut = (Icc a b' ∩ S_cut) ∪ (Ioc b' b ∩ S_cut) := by
        ext t; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩
          by_cases h : t ≤ b'
          · exact Or.inl ⟨⟨h1, h⟩, hs⟩
          · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hs⟩
        · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
          · exact ⟨⟨h1, h2.trans hb'b⟩, hs⟩
          · exact ⟨⟨hab'.trans h1.le, h2⟩, hs⟩
      have hdisj : Disjoint (Icc a b' ∩ S_cut) (Ioc b' b ∩ S_cut) := by
        rw [Set.disjoint_left]; rintro t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩; linarith
      have hd_ge : ∀ t, R r ≤ probeD (R r) (TG.v i) (fun u => S.U l u ω) t := by
        intro t; unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖TG.v i t - S.U l t ω‖)])
      have hmeas_Icc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → MeasurableSet (Icc u v ∩ S_cut) := by
        intro u v hau huv hvb
        have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hU := (S.continuousOn_U l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hr_e := (continuousOn_probeR (hX_cont.mono (Icc_subset_Icc hau hvb)) hY).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := (continuousOn_probeD hRpos (hX'_cont.mono (Icc_subset_Icc hau hvb)) hU).measurable_piecewise
          (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Icc u v ∩ S_cut = Icc u v ∩ {t | (Icc u v).piecewise (probeD (R r) (TG.v i) (fun u => S.U l u ω)) (fun _ => 0) t ≤
            (Icc u v).piecewise (probeR (TG.x i) (fun u => S.Y l u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Icc u v <;> simp [S_cut, ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_Icc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
          IntegrableOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹) (Icc u v ∩ S_cut) volume := by
        intro u v hau huv hvb
        have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hau hvb).trans hsubT)
        have hcont : ContinuousOn (fun t => (probeR (TG.x i) (fun t => S.Y l t ω) t ^ ν)⁻¹) (Icc u v ∩ S_cut) :=
          (((continuousOn_probeR (hX_cont.mono (Icc_subset_Icc hau hvb)) hY).mono Set.inter_subset_left).pow ν).inv₀
            fun t ht => pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable (hmeas_Icc u v hau huv hvb)) ((R r ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem (hmeas_Icc u v hau huv hvb)] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos hRpos ν) (pow_le_pow_left₀ hRpos.le ((hd_ge t).trans ht.2) ν)
      have hIoc_eq : Ioc b' b ∩ S_cut = (Icc b' b ∩ S_cut) \ {b'} := by
        ext t; simp only [mem_inter_iff, mem_Ioc, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨⟨h1.le, h2⟩, hs⟩, ne_of_gt h1⟩
        · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hne⟩; exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩, hs⟩
      have hmeas_Ioc : MeasurableSet (Ioc b' b ∩ S_cut) := by
        rw [hIoc_eq]; exact (hmeas_Icc b' b hab' hb'b le_rfl).diff (measurableSet_singleton b')
      unfold probeSingularIntegral probeRawIntegral
      rw [hunion, setIntegral_union hdisj hmeas_Ioc (hint_Icc a b' le_rfl hab' hb'b)
        ((hint_Icc b' b hab' hb'b le_rfl).mono_set (by rw [hIoc_eq]; exact Set.sdiff_subset))]
      refine add_le_add le_rfl ?_
      exact setIntegral_mono_set (hint_Icc b' b hab' hb'b le_rfl)
        (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
        (Filter.Eventually.of_forall (by rw [hIoc_eq]; exact Set.sdiff_subset))
    -- Prefix singular integral comparison for `l ∉ H4`.
    have hsing_nonhit : ∀ (l : Fin N), l ∉ H4 → ∀ (ν : ℕ), (ν = 2 ∨ ν = 3) →
        probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') ν ≤
          (2 : ℝ) ^ ν * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg ν := by
      intro l hl ν hν
      have hdomX : Icc a b' ∩ {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤
            probeR (TG.x i) (fun u => S.Y l u ω) t} = Icc a b' :=
        Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).1
      have hdomXs : Icc a b' ⊆ Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
            probeR Xs (fun u => S.Y l u ω) t} := fun t ht =>
        ⟨⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩, (hnonhit_geom l hl t ht).2.1⟩
      have hY_Jg : ContinuousOn (fun t => S.Y l t ω) Jg :=
        (S.continuousOn_Y l ω).mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          ((show timeGridPoint N kb ≤ s' by
            unfold s' timeGridPoint; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj)
              (by unfold timeGridStep; positivity)).trans hjT))
      have hXs_Jg : ContinuousOn Xs Jg :=
        hRep_X_cont.mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          (by
            unfold s' timeGridPoint
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity)))
      have hd_star_ge : ∀ t, R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
        intro t; unfold probeD probeB
        exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
          (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
      have hU_Jg : ContinuousOn (fun t => S.U l t ω) Jg :=
        (S.continuousOn_U l ω).mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          ((show timeGridPoint N kb ≤ s' by
            unfold s' timeGridPoint; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj)
              (by unfold timeGridStep; positivity)).trans hjT))
      have hXs'_Jg : ContinuousOn Xs' Jg :=
        hRep_X'_cont.mono (Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
          (by
            unfold s' timeGridPoint
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity)))
      have hmeas_Jg : MeasurableSet (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
            probeR Xs (fun u => S.Y l u ω) t}) := by
        have hr_e := (continuousOn_probeR hXs_Jg hY_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have hd_e := (continuousOn_probeD hRpos hXs'_Jg hU_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
        have heq : Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t} =
            Jg ∩ {t | Jg.piecewise (probeD (R r) Xs' (fun u => S.U l u ω)) (fun _ => 0) t ≤
              Jg.piecewise (probeR Xs (fun u => S.Y l u ω)) (fun _ => 0) t} := by
          ext t; by_cases ht : t ∈ Jg <;> simp [ht]
        rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
      have hint_Jg : IntegrableOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹)
          (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) volume := by
        have hcont : ContinuousOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹)
            (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) :=
          (((continuousOn_probeR hXs_Jg hY_Jg).mono Set.inter_subset_left).pow ν).inv₀ fun t ht =>
            pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le hRpos ((hd_star_ge t).trans ht.2)))
        refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
          (hcont.aestronglyMeasurable hmeas_Jg) ((R r ^ ν)⁻¹) ?_
        filter_upwards [ae_restrict_mem hmeas_Jg] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))]
        exact inv_anti₀ (pow_pos hRpos ν) (pow_le_pow_left₀ hRpos.le ((hd_star_ge t).trans ht.2) ν)
      have hcont_ab' : ContinuousOn (fun t => (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹) (Icc a b') := by
        refine (((continuousOn_probeR (hX_cont.mono (Icc_subset_Icc le_rfl hb'b))
          ((S.continuousOn_Y l ω).mono ((Icc_subset_Icc le_rfl hb'b).trans hsubT))).pow ν).inv₀) fun t ht => ?_
        have hpos := (hnonhit_geom l hl t ht).2.2.2
        exact pow_ne_zero ν (ne_of_gt (lt_of_lt_of_le (by positivity) (hnonhit_geom l hl t ht).2.2.1))
      unfold probeSingularIntegral probeRawIntegral
      rw [hdomX]
      calc ∫ t in Icc a b', (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume
          ≤ ∫ t in Icc a b', (2 : ℝ) ^ ν * (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume := by
            refine setIntegral_mono_on (hcont_ab'.integrableOn_compact isCompact_Icc)
              ((hint_Jg.mono_set hdomXs).const_mul ((2 : ℝ) ^ ν)) measurableSet_Icc fun t ht => ?_
            have hge := (hnonhit_geom l hl t ht).2.2.1
            have hpos := (hnonhit_geom l hl t ht).2.2.2
            calc (probeR (TG.x i) (fun u => S.Y l u ω) t ^ ν)⁻¹
                ≤ ((probeR Xs (fun u => S.Y l u ω) t / 2) ^ ν)⁻¹ :=
                  inv_anti₀ (pow_pos (by positivity) ν) (pow_le_pow_left₀ (by positivity) hge ν)
              _ = (2 : ℝ) ^ ν * (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ := by
                  rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
        _ = (2 : ℝ) ^ ν * ∫ t in Icc a b', (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume :=
            integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ ν * ∫ t in Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
              probeR Xs (fun u => S.Y l u ω) t}, (probeR Xs (fun u => S.Y l u ω) t ^ ν)⁻¹ ∂volume :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Jg
              (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) ν))
              (Filter.Eventually.of_forall hdomXs)) (by positivity)
    refine ⟨hcard_le, ?_, ?_, ?_⟩
    · -- Bound 2: `ν = 2` singular integral on `Icc a b`.
      have hsplit_sum : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) 2 ≤
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2) +
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) 2) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hsing_split l 2 (Or.inl rfl)) (inv_nonneg.mpr hNpos.le)
      have hpref2 : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
          (16 * Cconc * Cs + 4 * Cconc) * probeH N := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        have hhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
            16 * Cconc * Cs * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
              (H4.card : ℝ) * (Cs * probeLog N / R r) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (Cs * probeLog N / R r) :=
                  Finset.sum_le_sum fun l _ => (hsing_le_single_TG l 2 (Or.inl rfl)).trans (hsingle_TG l).1
              _ = (H4.card : ℝ) * (Cs * probeLog N / R r) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (Cs * probeLog N / R r)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 16 * Cconc * Cs * (R r * probeLog N) * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]
            _ ≤ 16 * Cconc * Cs * 1 * probeH N := by gcongr
            _ = 16 * Cconc * Cs * probeH N := by ring
        have hnonhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
            4 * Cconc * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
              4 * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (4 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) :=
                  Finset.sum_le_sum fun l hl => by
                    have h := hsing_nonhit l (Finset.mem_filter.mp hl).2 2 (Or.inl rfl)
                    norm_num at h; exact h
              _ ≤ ∑ l : Fin N, (4 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by norm_num) (integral_nonneg fun t => inv_nonneg.mpr (sq_nonneg _))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 4 * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 2) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 4 * (Cconc * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.1 (by norm_num)
            _ = 4 * Cconc * probeH N := by ring
        linarith
      have hC_ge : 16 * Cconc * Cs + 4 * Cconc + 1 ≤ Cwin :=
        (by linarith [hCconc] : 16 * Cconc * Cs + 4 * Cconc + 1 ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _ ≤ (16 * Cconc * Cs + 4 * Cconc) * probeH N + probeH N := by linarith
        _ = (16 * Cconc * Cs + 4 * Cconc + 1) * probeH N := by ring
        _ ≤ Cwin * probeH N := mul_le_mul_of_nonneg_right hC_ge hhpos.le
    · -- Bound 3: `ν = 3` singular integral on `Icc a b`.
      have hsplit_sum : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) 3 ≤
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3) +
          ((N : ℝ)⁻¹ * ∑ l : Fin N,
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b) 3) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hsing_split l 3 (Or.inr rfl)) (inv_nonneg.mpr hNpos.le)
      have hpref3 : (N : ℝ)⁻¹ * ∑ l : Fin N,
          probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
          (16 * Cconc * Cs + 8 * Cconc) * probeLog N * probeH N := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        have hhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
            16 * Cconc * Cs * probeLog N * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
              (H4.card : ℝ) * (Cs * probeLog N / R r ^ 2) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (Cs * probeLog N / R r ^ 2) :=
                  Finset.sum_le_sum fun l _ => (hsing_le_single_TG l 3 (Or.inr rfl)).trans (hsingle_TG l).2
              _ = (H4.card : ℝ) * (Cs * probeLog N / R r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (Cs * probeLog N / R r ^ 2)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 16 * Cconc * Cs * probeLog N * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]
        have hnonhit_part : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
            8 * Cconc * probeLog N * probeH N := by
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 3 ≤
              8 * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (8 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum fun l hl => by
                    have h := hsing_nonhit l (Finset.mem_filter.mp hl).2 3 (Or.inr rfl)
                    norm_num at h; exact h
              _ ≤ ∑ l : Fin N, (8 * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by norm_num) (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 8 * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 8 * (Cconc * probeLog N * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.2.1 (by norm_num)
            _ = 8 * Cconc * probeLog N * probeH N := by ring
        linarith
      have hC_ge : 16 * Cconc * Cs + 8 * Cconc + 1 ≤ Cwin :=
        (by linarith : 16 * Cconc * Cs + 8 * Cconc + 1 ≤ 16 * Cconc * Cs + 8 * Cconc + 2).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      calc (N : ℝ)⁻¹ * ∑ l : Fin N, _
          ≤ (16 * Cconc * Cs + 8 * Cconc) * probeLog N * probeH N + probeLog N * probeH N := by linarith
        _ = (16 * Cconc * Cs + 8 * Cconc + 1) * (probeLog N * probeH N) := by ring
        _ ≤ Cwin * (probeLog N * probeH N) := mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hLpos.le hhpos.le)
        _ = Cwin * probeLog N * probeH N := by ring
    · -- Bound 4: Signed field integral on `Icc a b`.
      -- Split `Icc a b` into `Icc a b'` + `Icc b' b` (the tail `Icc b' b` is already bounded by `htailF`).
      have hfield_split : ∀ (X₀ X₀' : ℝ → R3) (u m₀ v : ℝ),
          u ≤ m₀ → m₀ ≤ v → Icc u v ⊆ Icc 0 B.T →
          ContinuousOn X₀ (Icc u v) → ContinuousOn X₀' (Icc u v) →
          ∀ l : Fin N,
            probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v) =
              probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u m₀) +
              probeFieldIntegral X₀ X₀' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc m₀ v) := by
        intro X₀ X₀' u m₀ v hum hmv huvT hX₀ hX₀' l
        let Sc : Set ℝ := {t | probeD (R r) X₀' (fun t => S.U l t ω) t ≤ probeR X₀ (fun t => S.Y l t ω) t}
        have hunion : Icc u v ∩ Sc = (Icc u m₀ ∩ Sc) ∪ (Ioc m₀ v ∩ Sc) := by
          ext t; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hs⟩
            by_cases h : t ≤ m₀
            · exact Or.inl ⟨⟨h1, h⟩, hs⟩
            · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hs⟩
          · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
            · exact ⟨⟨h1, h2.trans hmv⟩, hs⟩
            · exact ⟨⟨hum.trans h1.le, h2⟩, hs⟩
        have hdisj : Disjoint (Icc u m₀ ∩ Sc) (Ioc m₀ v ∩ Sc) := by
          rw [Set.disjoint_left]; rintro t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩; linarith
        have hIoc_ae : (Ioc m₀ v ∩ Sc : Set ℝ) =ᵐ[volume] (Icc m₀ v ∩ Sc : Set ℝ) := by
          rw [MeasureTheory.ae_eq_set]
          refine ⟨?_, ?_⟩
          · have hemp : (Ioc m₀ v ∩ Sc) \ (Icc m₀ v ∩ Sc) = ∅ := by
              ext t
              simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨⟨h1, h2⟩, hs⟩, hnot⟩
              exact hnot ⟨⟨h1.le, h2⟩, hs⟩
            rw [hemp, measure_empty]
          · refine measure_mono_null (fun t ht => ?_) (measure_singleton m₀)
            simp only [Set.mem_sdiff, mem_inter_iff, mem_Icc, mem_Ioc, mem_singleton_iff] at ht ⊢
            by_contra hne
            exact ht.2 ⟨⟨lt_of_le_of_ne ht.1.1.1 (Ne.symm hne), ht.1.1.2⟩, ht.1.2⟩
        have hd_ge : ∀ t, R r ≤ probeD (R r) X₀' (fun t => S.U l t ω) t := by
          intro t; unfold probeD probeB
          exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
            (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖X₀' t - S.U l t ω‖)])
        have hmeas_sub : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ v → MeasurableSet (Icc p q ∩ Sc) := by
          intro p q hup hpq hqv
          have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hU := (S.continuousOn_U l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hr_e := (continuousOn_probeR (hX₀.mono (Icc_subset_Icc hup hqv)) hY).measurable_piecewise
            (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
          have hd_e := (continuousOn_probeD hRpos (hX₀'.mono (Icc_subset_Icc hup hqv)) hU).measurable_piecewise
            (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
          have heq : Icc p q ∩ Sc = Icc p q ∩ {t | (Icc p q).piecewise (probeD (R r) X₀' (fun t => S.U l t ω)) (fun _ => 0) t ≤
              (Icc p q).piecewise (probeR X₀ (fun t => S.Y l t ω)) (fun _ => 0) t} := by
            ext t; by_cases ht : t ∈ Icc p q <;> simp [Sc, ht]
          rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
        have hint_sub : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ v →
            IntegrableOn (fun t => coulombK (X₀ t - S.Y l t ω)) (Icc p q ∩ Sc) volume := by
          intro p q hup hpq hqv
          have hY := (S.continuousOn_Y l ω).mono ((Icc_subset_Icc hup hqv).trans huvT)
          have hcont : ContinuousOn (fun t => coulombK (X₀ t - S.Y l t ω)) (Icc p q ∩ Sc) := by
            unfold coulombK
            have hdiff : ContinuousOn (fun t => X₀ t - S.Y l t ω) (Icc p q ∩ Sc) :=
              ((hX₀.mono (Icc_subset_Icc hup hqv)).sub hY).mono Set.inter_subset_left
            refine ((hdiff.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hdiff
            exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)))
          refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
            (hcont.aestronglyMeasurable (hmeas_sub p q hup hpq hqv)) ((R r ^ 2)⁻¹) ?_
          filter_upwards [ae_restrict_mem (hmeas_sub p q hup hpq hqv)] with t ht
          have hpos : 0 < ‖X₀ t - S.Y l t ω‖ := lt_of_lt_of_le hRpos ((hd_ge t).trans ht.2)
          have hK : ‖coulombK (X₀ t - S.Y l t ω)‖ = (‖X₀ t - S.Y l t ω‖ ^ 2)⁻¹ := by
            unfold coulombK; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
            field_simp [ne_of_gt hpos]
          rw [hK]
          exact inv_anti₀ (pow_pos hRpos 2) (pow_le_pow_left₀ hRpos.le ((hd_ge t).trans ht.2) 2)
        have hmeas_Ioc : MeasurableSet (Ioc m₀ v ∩ Sc) := by
          have heq : Ioc m₀ v ∩ Sc = (Icc m₀ v ∩ Sc) \ {m₀} := by
            ext t; simp only [mem_inter_iff, mem_Ioc, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, hs⟩; exact ⟨⟨⟨h1.le, h2⟩, hs⟩, ne_of_gt h1⟩
            · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hne⟩; exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩, hs⟩
          rw [heq]; exact (hmeas_sub m₀ v hum hmv le_rfl).diff (measurableSet_singleton m₀)
        unfold probeFieldIntegral
        rw [hunion, setIntegral_union hdisj hmeas_Ioc (hint_sub u m₀ le_rfl hum hmv)
          ((hint_sub m₀ v hum hmv le_rfl).congr_set_ae hIoc_ae),
          setIntegral_congr_set hIoc_ae]
      -- Also split `∫_{Icc a b} B.E t (X t)` into `Icc a b'` + `Icc b' b`.
      have hE_split : ∀ (X₀ : ℝ → R3) (u m₀ v : ℝ),
          u ≤ m₀ → m₀ ≤ v → Icc u v ⊆ Icc 0 B.T → ContinuousOn X₀ (Icc u v) →
          ∫ t in Icc u v, B.E t (X₀ t) ∂volume =
            (∫ t in Icc u m₀, B.E t (X₀ t) ∂volume) + ∫ t in Icc m₀ v, B.E t (X₀ t) ∂volume := by
        intro X₀ u m₀ v hum hmv huvT hX₀
        have hEcont : ContinuousOn (fun t => B.E t (X₀ t)) (Icc u v) :=
          B.hE_cont.comp (continuousOn_id.prodMk hX₀) (fun t ht => ⟨huvT ht, trivial⟩)
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (hum.trans hmv),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hum,
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hmv]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hEcont.mono (Icc_subset_Icc le_rfl hmv)).intervalIntegrable_of_Icc hum)
          ((hEcont.mono (Icc_subset_Icc hum le_rfl)).intervalIntegrable_of_Icc hmv)).symm
      -- Split total error on `Icc a b` into prefix `Icc a b'` + tail `Icc b' b`.
      have htot_split :
          (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b)) -
            ∫ t in Icc a b, B.E t (TG.x i t) ∂volume =
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (TG.x i t) ∂volume) +
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) -
            ∫ t in Icc b' b, B.E t (TG.x i t) ∂volume) := by
        have hsum : ∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b) =
            (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) +
            (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => hfield_split (TG.x i) (TG.v i) a b' b hab' hb'b hsubT hX_cont hX'_cont l
        rw [hsum, smul_add, hE_split (TG.x i) a b' b hab' hb'b hsubT hX_cont]
        abel
      -- Now bound the prefix `Icc a b'` by comparing against `(Xs, Xs')` on `Jg = Icc t_ka t_kb`.
      have hJg_sub_s' : Jg ⊆ Icc 0 s' := Icc_subset_Icc (by unfold timeGridPoint timeGridStep; positivity)
        (by
          unfold s' timeGridPoint
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkbj) (by unfold timeGridStep; positivity))
      have hJg_sub_T : Jg ⊆ Icc 0 B.T := hJg_sub_s'.trans (Icc_subset_Icc_right hjT)
      have hXs_Jg_cont : ContinuousOn Xs Jg := hRep_X_cont.mono hJg_sub_s'
      have hXs'_Jg_cont : ContinuousOn Xs' Jg := hRep_X'_cont.mono hJg_sub_s'
      -- Step A: Compare `Xs` on `Icc a b'` with `Xs` on `Jg` (the two end slivers `[t_ka, a]` and `[b', t_kb]` each have length ≤ `N⁻²⁰`).
      have hsliver_Xs :
          ‖((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
              ∫ t in Jg, B.E t (Xs t) ∂volume)‖ ≤
            R r * probeLog N * probeH N := by
        have hka_b' : timeGridPoint N ka ≤ b' := hka_le.trans hab'
        have hsum_Jg : ∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg =
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) +
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) +
            (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hfield_split Xs Xs' (timeGridPoint N ka) b' (timeGridPoint N kb) hka_b' hkb_ge hJg_sub_T hXs_Jg_cont hXs'_Jg_cont l,
            hfield_split Xs Xs' (timeGridPoint N ka) a b' hka_le hab'
              ((Icc_subset_Icc le_rfl hkb_ge).trans hJg_sub_T)
              (hXs_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge))
              (hXs'_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge)) l]
        have hE_Jg : ∫ t in Jg, B.E t (Xs t) ∂volume =
            (∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) +
            (∫ t in Icc a b', B.E t (Xs t) ∂volume) +
            (∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume) := by
          rw [hE_split Xs (timeGridPoint N ka) b' (timeGridPoint N kb) hka_b' hkb_ge hJg_sub_T hXs_Jg_cont,
            hE_split Xs (timeGridPoint N ka) a b' hka_le hab'
              ((Icc_subset_Icc le_rfl hkb_ge).trans hJg_sub_T)
              (hXs_Jg_cont.mono (Icc_subset_Icc le_rfl hkb_ge))]
        have hdiff_eq :
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
              ∫ t in Jg, B.E t (Xs t) ∂volume) =
            -((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) -
              ∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) -
              ∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume) := by
          rw [hsum_Jg, hE_Jg, smul_add, smul_add]; abel
        have hbd_sliver : ∀ u v : ℝ, timeGridPoint N ka ≤ u → u ≤ v → v ≤ timeGridPoint N kb →
            ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)) -
              ∫ t in Icc u v, B.E t (Xs t) ∂volume‖ ≤ (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by
          intro u v hku huv hvk
          have huv_Jg : Icc u v ⊆ Jg := Icc_subset_Icc hku hvk
          have h1 : ‖(N : ℝ)⁻¹ • ∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ ≤
              (v - u) * (R r ^ 2)⁻¹ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
            calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, _‖
                ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc u v)‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
              _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, ((v - u) * (R r ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
                    (probe_trivial_integral_bounds B hRpos huv (hXs_Jg_cont.mono huv_Jg) (hXs'_Jg_cont.mono huv_Jg)
                      ((S.continuousOn_Y l ω).mono (huv_Jg.trans hJg_sub_T))
                      ((S.continuousOn_U l ω).mono (huv_Jg.trans hJg_sub_T))).2.2)
                    (inv_nonneg.mpr hNpos.le)
              _ = (v - u) * (R r ^ 2)⁻¹ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
          have hE : ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖ ≤ (v - u) * B.Emax := by
            have hEcont : ContinuousOn (fun t => B.E t (Xs t)) (Icc u v) :=
              B.hE_cont.comp (continuousOn_id.prodMk (hXs_Jg_cont.mono huv_Jg)) (fun t ht => ⟨hJg_sub_T (huv_Jg ht), trivial⟩)
            calc ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖
                ≤ ∫ t in Icc u v, ‖B.E t (Xs t)‖ ∂volume := norm_integral_le_integral_norm _
              _ ≤ ∫ _t in Icc u v, B.Emax ∂volume :=
                  setIntegral_mono_on (hEcont.integrableOn_compact isCompact_Icc).norm
                    (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                    (fun t ht => B.hE_bound t (hJg_sub_T (huv_Jg ht)) _)
              _ = (v - u) * B.Emax := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
          calc ‖_ - _‖ ≤ ‖(N : ℝ)⁻¹ • ∑ l : Fin N, _‖ + ‖∫ t in Icc u v, B.E t (Xs t) ∂volume‖ := norm_sub_le _ _
            _ ≤ (v - u) * (R r ^ 2)⁻¹ + (v - u) * B.Emax := add_le_add h1 hE
            _ = (v - u) * ((R r ^ 2)⁻¹ + B.Emax) := by ring
        rw [hdiff_eq]
        have hlen_sum : (a - timeGridPoint N ka) + (timeGridPoint N kb - b') ≤ 2 * timeGridStep N := by linarith
        have h1 := hbd_sliver (timeGridPoint N ka) a le_rfl hka_le (hab'.trans hkb_ge)
        have h2 := hbd_sliver b' (timeGridPoint N kb) hka_b' hkb_ge le_rfl
        have h3 : ‖-((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc (timeGridPoint N ka) a)) -
              ∫ t in Icc (timeGridPoint N ka) a, B.E t (Xs t) ∂volume) -
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' (timeGridPoint N kb))) -
              ∫ t in Icc b' (timeGridPoint N kb), B.E t (Xs t) ∂volume)‖ ≤
            ((a - timeGridPoint N ka) + (timeGridPoint N kb - b')) * ((R r ^ 2)⁻¹ + B.Emax) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
          linarith [h1, h2]
        have h4 : ((a - timeGridPoint N ka) + (timeGridPoint N kb - b')) * ((R r ^ 2)⁻¹ + B.Emax) ≤
            2 * timeGridStep N * ((R r ^ 3)⁻¹ + (R r ^ 2)⁻¹ + B.Emax) :=
          mul_le_mul hlen_sum (by linarith [inv_nonneg.mpr (pow_nonneg hRpos.le 3)])
            (by positivity) (by unfold timeGridStep; positivity)
        have hRh : R r * probeH N ≤ R r * probeLog N * probeH N := by
          have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hRpos.le hhpos.le); linarith
        exact h3.trans (h4.trans (hsliver_R.trans hRh))
      -- Step B: Compare `∫_{Icc a b'} B.E t (X t)` with `∫_{Icc a b'} B.E t (Xs t)`.
      have hE_diff : ‖(∫ t in Icc a b', B.E t (TG.x i t) ∂volume) -
            (∫ t in Icc a b', B.E t (Xs t) ∂volume)‖ ≤ B.L0 * R r * probeLog N * probeH N := by
        have hE1 : ContinuousOn (fun t => B.E t (TG.x i t)) (Icc a b') :=
          B.hE_cont.comp (continuousOn_id.prodMk (hX_cont.mono (Icc_subset_Icc le_rfl hb'b)))
            (fun t ht => ⟨hsubT (Icc_subset_Icc le_rfl hb'b ht), trivial⟩)
        have hE2 : ContinuousOn (fun t => B.E t (Xs t)) (Icc a b') :=
          B.hE_cont.comp (continuousOn_id.prodMk (hXs_Jg_cont.mono (Icc_subset_Icc hka_le hkb_ge)))
            (fun t ht => ⟨hsubT (Icc_subset_Icc le_rfl hb'b ht), trivial⟩)
        rw [← integral_sub (hE1.integrableOn_compact isCompact_Icc) (hE2.integrableOn_compact isCompact_Icc)]
        calc ‖∫ t in Icc a b', (B.E t (TG.x i t) - B.E t (Xs t)) ∂volume‖
            ≤ ∫ t in Icc a b', ‖B.E t (TG.x i t) - B.E t (Xs t)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ _t in Icc a b', (B.L0 * (R r / 10)) ∂volume := by
              refine setIntegral_mono_on ((hE1.sub hE2).integrableOn_compact isCompact_Icc).norm
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t ht => ?_
              have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
              exact (B.hE_lip t ⟨ht_s'.1, ht_s'.2.trans hjT⟩ _ _).trans
                (mul_le_mul_of_nonneg_left (hqx_i t ht_s') B.hL0)
          _ = (b' - a) * (B.L0 * (R r / 10)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hab')]
          _ ≤ probeH N * (B.L0 * R r) := by
              have hL0_nn : 0 ≤ B.L0 := B.hL0
              have h1 : b' - a ≤ probeH N := by linarith
              have h2 : B.L0 * (R r / 10) ≤ B.L0 * R r := by nlinarith [B.hL0]
              exact mul_le_mul h1 h2 (by positivity) hhpos.le
          _ ≤ B.L0 * R r * probeLog N * probeH N := by
              have hL0_nn : 0 ≤ B.L0 := B.hL0
              have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ B.L0 * R r * probeH N)
              linarith
      -- Step C: Compare `N⁻¹ • ∑ probeFieldIntegral X` with `N⁻¹ • ∑ probeFieldIntegral Xs` on `Icc a b'`.
      have hF_diff : ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i)
              (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs'
              (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))‖ ≤
          (32 * Cconc * Cs + 4 * Cconc) * R r * probeLog N * probeH N := by
        rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
        have hsum_le : ‖∑ l : Fin N, (probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))‖ ≤
            ∑ l : Fin N, ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ :=
          norm_sum_le _ _
        refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)).trans ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N => l ∈ H4), mul_add]
        -- Hit particles `l ∈ H4`: each has norm ≤ `2 * Cs * L / R`.
        have hhit_F : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
            ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
            32 * Cconc * Cs * R r * probeLog N * probeH N := by
          have hnorm_K : ∀ y : R3, ‖coulombK y‖ = (‖y‖ ^ 2)⁻¹ := by
            intro y; by_cases hy : y = 0
            · subst hy; simp [coulombK]
            · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
              unfold coulombK; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
              field_simp [ne_of_gt hpos]
          have hsingle_Rep_le : ∀ l : Fin N,
              probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 ≤
                Cs * probeLog N / R r := by
            intro l
            have hY_s' : ContinuousOn (fun t => S.Y l t ω) (Icc 0 s') := (S.continuousOn_Y l ω).mono (Icc_subset_Icc_right hjT)
            have hU_s' : ContinuousOn (fun t => S.U l t ω) (Icc 0 s') := (S.continuousOn_U l ω).mono (Icc_subset_Icc_right hjT)
            have hd_ge : ∀ t, R r / 2 ≤ probeD (R r) Xs' (fun t => S.U l t ω) t / 2 := by
              intro t; have h1 : R r ≤ probeD (R r) Xs' (fun t => S.U l t ω) t := by
                unfold probeD probeB
                exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
                  (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
              linarith
            have hmeas_dom : MeasurableSet (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') := by
              unfold probeSingleDomain
              have hr_e := (continuousOn_probeR hRep_X_cont hY_s').measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have hd_e := ((continuousOn_probeD hRpos hRep_X'_cont hU_s').div_const 2).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have heq : Icc 0 s' ∩ {t | probeD (R r) Xs' (fun t => S.U l t ω) t / 2 ≤ probeR Xs (fun t => S.Y l t ω) t} =
                  Icc 0 s' ∩ {t | (Icc 0 s').piecewise (fun t => probeD (R r) Xs' (fun t => S.U l t ω) t / 2) (fun _ => 0) t ≤
                    (Icc 0 s').piecewise (probeR Xs (fun t => S.Y l t ω)) (fun _ => 0) t} := by
                ext t; by_cases ht : t ∈ Icc 0 s' <;> simp [ht]
              rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
            have hint_dom : IntegrableOn (fun t => (probeR Xs (fun t => S.Y l t ω) t ^ 2)⁻¹)
                (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') volume := by
              have hcont : ContinuousOn (fun t => (probeR Xs (fun t => S.Y l t ω) t ^ 2)⁻¹)
                  (probeSingleDomain Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) s') :=
                (((continuousOn_probeR hRep_X_cont hY_s').mono Set.inter_subset_left).pow 2).inv₀ fun t ht =>
                  pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R r / 2) ((hd_ge t).trans ht.2)))
              refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
                (hcont.aestronglyMeasurable hmeas_dom) (((R r / 2) ^ 2)⁻¹) ?_
              filter_upwards [ae_restrict_mem hmeas_dom] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
              exact inv_anti₀ (pow_pos (by positivity) 2) (pow_le_pow_left₀ (by positivity) ((hd_ge t).trans ht.2) 2)
            refine (setIntegral_mono_set hint_dom
              (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (sq_nonneg _))
              (Filter.Eventually.of_forall fun t (ht : t ∈ Icc a b' ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) =>
                ⟨⟨ha0.trans ht.1.1, ht.1.2.trans hb's'⟩,
                  (half_le_self (probeD_pos hRpos Xs' (fun t => S.U l t ω) t).le).trans ht.2⟩)).trans (hsingle_Rep l).1
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4),
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              (H4.card : ℝ) * (2 * Cs * probeLog N / R r) := by
            have hf : Finset.univ.filter (fun l : Fin N => l ∈ H4) = H4 := by ext l; simp
            rw [hf]
            calc ∑ l ∈ H4, _ ≤ ∑ _l ∈ H4, (2 * Cs * probeLog N / R r) := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  have hF1 : ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
                      Cs * probeLog N / R r := by
                    calc ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖
                        ≤ probeSingularIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 := by
                          calc _ ≤ ∫ t in _, ‖coulombK (TG.x i t - S.Y l t ω)‖ ∂volume := norm_integral_le_integral_norm _
                            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hnorm_K]; rfl)
                      _ ≤ Cs * probeLog N / R r := (hsing_le_single_TG l 2 (Or.inl rfl)).trans (hsingle_TG l).1
                  have hF2 : ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
                      Cs * probeLog N / R r := by
                    calc ‖probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖
                        ≤ probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') 2 := by
                          calc _ ≤ ∫ t in _, ‖coulombK (Xs t - S.Y l t ω)‖ ∂volume := norm_integral_le_integral_norm _
                            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hnorm_K]; rfl)
                      _ ≤ Cs * probeLog N / R r := hsingle_Rep_le l
                  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
                    _ ≤ Cs * probeLog N / R r + Cs * probeLog N / R r := add_le_add hF1 hF2
                    _ = 2 * Cs * probeLog N / R r := by ring
              _ = (H4.card : ℝ) * (2 * Cs * probeLog N / R r) := by rw [Finset.sum_const, nsmul_eq_mul]
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∈ H4), _
              ≤ (N : ℝ)⁻¹ * ((16 * Cconc * (N : ℝ) * R r ^ 2 * probeH N) * (2 * Cs * probeLog N / R r)) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hH4_card (by positivity)))
                  (inv_nonneg.mpr hNpos.le)
            _ = 32 * Cconc * Cs * R r * probeLog N * probeH N := by
                field_simp [ne_of_gt hNpos, ne_of_gt hRpos]; ring
        -- Non-hit particles `l ∉ H4`: cutoff sets are both `Icc a b'`, apply `probe_norm_coulombK_sub_le_of_ge`.
        have hnonhit_F : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
            ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
              probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
            4 * Cconc * R r * probeLog N * probeH N := by
          have hterm : ∀ l : Fin N, l ∉ H4 →
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            intro l hl
            have hdomX : Icc a b' ∩ {t | probeD (R r) (TG.v i) (fun u => S.U l u ω) t ≤
                  probeR (TG.x i) (fun u => S.Y l u ω) t} = Icc a b' :=
              Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).1
            have hdomXs : Icc a b' ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t} = Icc a b' :=
              Set.inter_eq_left.mpr fun t ht => (hnonhit_geom l hl t ht).2.1
            have hdomXs_Jg : Icc a b' ⊆ Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t} := fun t ht =>
              ⟨⟨hka_le.trans ht.1, ht.2.trans hkb_ge⟩, (hnonhit_geom l hl t ht).2.1⟩
            have hY_ab' : ContinuousOn (fun t => S.Y l t ω) (Icc a b') :=
              (S.continuousOn_Y l ω).mono ((Icc_subset_Icc le_rfl hb'b).trans hsubT)
            have hK1 : ContinuousOn (fun t => coulombK (TG.x i t - S.Y l t ω)) (Icc a b') := by
              unfold coulombK
              have hd := (hX_cont.mono (Icc_subset_Icc le_rfl hb'b)).sub hY_ab'
              refine ((hd.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hd
              have hpos := (hnonhit_geom l hl t ht).2.2.2
              exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (by positivity) (hnonhit_geom l hl t ht).2.2.1))
            have hK2 : ContinuousOn (fun t => coulombK (Xs t - S.Y l t ω)) (Icc a b') := by
              unfold coulombK
              have hd := (hXs_Jg_cont.mono (Icc_subset_Icc hka_le hkb_ge)).sub hY_ab'
              refine ((hd.norm.pow 3).inv₀ fun t ht => ?_).smul (M := ℝ) hd
              exact pow_ne_zero 3 (ne_of_gt (hnonhit_geom l hl t ht).2.2.2)
            have hY_Jg : ContinuousOn (fun t => S.Y l t ω) Jg := (S.continuousOn_Y l ω).mono hJg_sub_T
            have hU_Jg : ContinuousOn (fun t => S.U l t ω) Jg := (S.continuousOn_U l ω).mono hJg_sub_T
            have hd_star_ge : ∀ t, R r ≤ probeD (R r) Xs' (fun u => S.U l u ω) t := by
              intro t; unfold probeD probeB
              exact (le_div_iff₀ (lt_min one_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hRpos) (le_max_left _ _)))).mpr
                (by nlinarith [min_le_left (1 : ℝ) (max (Real.sqrt (R r)) ‖Xs' t - S.U l t ω‖)])
            have hmeas_Jg : MeasurableSet (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                  probeR Xs (fun u => S.Y l u ω) t}) := by
              have hr_e := (continuousOn_probeR hXs_Jg_cont hY_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have hd_e := (continuousOn_probeD hRpos hXs'_Jg_cont hU_Jg).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
              have heq : Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t} =
                  Jg ∩ {t | Jg.piecewise (probeD (R r) Xs' (fun u => S.U l u ω)) (fun _ => 0) t ≤
                    Jg.piecewise (probeR Xs (fun u => S.Y l u ω)) (fun _ => 0) t} := by
                ext t; by_cases ht : t ∈ Jg <;> simp [ht]
              rw [heq]; exact measurableSet_Icc.inter (measurableSet_le hd_e hr_e)
            have hint_Jg : IntegrableOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹)
                (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) volume := by
              have hcont : ContinuousOn (fun t => (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹)
                  (Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤ probeR Xs (fun u => S.Y l u ω) t}) :=
                (((continuousOn_probeR hXs_Jg_cont hY_Jg).mono Set.inter_subset_left).pow 3).inv₀ fun t ht =>
                  pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hRpos ((hd_star_ge t).trans ht.2)))
              refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top)
                (hcont.aestronglyMeasurable hmeas_Jg) ((R r ^ 3)⁻¹) ?_
              filter_upwards [ae_restrict_mem hmeas_Jg] with t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))]
              exact inv_anti₀ (pow_pos hRpos 3) (pow_le_pow_left₀ hRpos.le ((hd_star_ge t).trans ht.2) 3)
            unfold probeFieldIntegral probeSingularIntegral probeRawIntegral
            rw [hdomX, hdomXs, ← integral_sub (hK1.integrableOn_compact isCompact_Icc) (hK2.integrableOn_compact isCompact_Icc)]
            calc ‖∫ t in Icc a b', (coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)) ∂volume‖
                ≤ ∫ t in Icc a b', ‖coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)‖ ∂volume :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ t in Icc a b', (4 * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹) ∂volume := by
                  refine setIntegral_mono_on ((hK1.sub hK2).integrableOn_compact isCompact_Icc).norm
                    ((hint_Jg.mono_set hdomXs_Jg).const_mul (4 * R r)) measurableSet_Icc fun t ht => ?_
                  have hpos := (hnonhit_geom l hl t ht).2.2.2
                  have hge := (hnonhit_geom l hl t ht).2.2.1
                  have hsec := probe_norm_coulombK_sub_le_of_ge (ρ := probeR Xs (fun u => S.Y l u ω) t / 2)
                    (by positivity) hge (half_le_self hpos.le)
                  have hsub_eq : (TG.x i t - S.Y l t ω) - (Xs t - S.Y l t ω) = TG.x i t - Xs t := by abel
                  rw [hsub_eq] at hsec
                  have ht_s' : t ∈ Icc 0 s' := ⟨ha0.trans ht.1, ht.2.trans hb's'⟩
                  calc ‖coulombK (TG.x i t - S.Y l t ω) - coulombK (Xs t - S.Y l t ω)‖
                      ≤ (4 / (probeR Xs (fun u => S.Y l u ω) t / 2) ^ 3) * (R r / 10) :=
                        hsec.trans (mul_le_mul_of_nonneg_left (hqx_i t ht_s') (by positivity))
                    _ = (32 / 10) * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by
                        field_simp [ne_of_gt hpos]; ring
                    _ ≤ 4 * R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by
                        have : 0 ≤ R r * (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ := by positivity
                        nlinarith
              _ = 4 * R r * ∫ t in Icc a b', (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ ∂volume :=
                  integral_const_mul _ _
              _ ≤ 4 * R r * ∫ t in Jg ∩ {t | probeD (R r) Xs' (fun u => S.U l u ω) t ≤
                    probeR Xs (fun u => S.Y l u ω) t}, (probeR Xs (fun u => S.Y l u ω) t ^ 3)⁻¹ ∂volume :=
                  mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_Jg
                    (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
                    (Filter.Eventually.of_forall hdomXs_Jg)) (by positivity)
          have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
              ‖probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b') -
                probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')‖ ≤
              4 * R r * ∑ l : Fin N, probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3 := by
            rw [Finset.mul_sum]
            calc ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
                ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4),
                    (4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum fun l hl => hterm l (Finset.mem_filter.mp hl).2
              _ ≤ ∑ l : Fin N, (4 * R r * probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => by
                    unfold probeSingularIntegral probeRawIntegral
                    exact mul_nonneg (by positivity) (integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg _ _ t) 3))
          calc (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.filter (fun l : Fin N => l ∉ H4), _
              ≤ 4 * R r * ((N : ℝ)⁻¹ * ∑ l : Fin N,
                  probeSingularIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg 3) := by
                have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le); linarith
            _ ≤ 4 * R r * (Cconc * probeLog N * probeH N) := mul_le_mul_of_nonneg_left hgoodI.1.2.2.1 (by positivity)
            _ = 4 * Cconc * R r * probeLog N * probeH N := by ring
        linarith
      -- Assemble the prefix + tail signed field bound!
      have hpref_F :
          ‖(N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (TG.x i t) ∂volume‖ ≤
          (32 * Cconc * Cs + 5 * Cconc + B.L0 + 1) * R r * probeLog N * probeH N := by
        let vF : R3 := (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
          (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b'))
        let vE : R3 := (∫ t in Icc a b', B.E t (TG.x i t) ∂volume) - (∫ t in Icc a b', B.E t (Xs t) ∂volume)
        let vS : R3 := ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
            ∫ t in Icc a b', B.E t (Xs t) ∂volume) -
          ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
            ∫ t in Jg, B.E t (Xs t) ∂volume)
        let vG : R3 := (N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral Xs Xs' (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) Jg) -
          ∫ t in Jg, B.E t (Xs t) ∂volume
        have hdecomp :
            ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
              ∫ t in Icc a b', B.E t (TG.x i t) ∂volume) = ((vF - vE) + vS) + vG := by
          dsimp only [vF, vE, vS, vG]; abel
        rw [hdecomp]
        have ht1 : ‖((vF - vE) + vS) + vG‖ ≤ ‖(vF - vE) + vS‖ + ‖vG‖ := norm_add_le _ _
        have ht2 : ‖(vF - vE) + vS‖ ≤ ‖vF - vE‖ + ‖vS‖ := norm_add_le _ _
        have ht3 : ‖vF - vE‖ ≤ ‖vF‖ + ‖vE‖ := norm_sub_le _ _
        have hvF : ‖vF‖ ≤ (32 * Cconc * Cs + 4 * Cconc) * R r * probeLog N * probeH N := hF_diff
        have hvE : ‖vE‖ ≤ B.L0 * R r * probeLog N * probeH N := hE_diff
        have hvS : ‖vS‖ ≤ R r * probeLog N * probeH N := hsliver_Xs
        have hvG : ‖vG‖ ≤ Cconc * R r * probeLog N * probeH N := hgoodI.1.2.2.2
        linarith
      have hC_ge : 32 * Cconc * Cs + 5 * Cconc + B.L0 + 2 ≤ Cwin :=
        (by linarith : 32 * Cconc * Cs + 5 * Cconc + B.L0 + 2 ≤ 32 * Cconc * Cs + 5 * Cconc + B.L0 + 3).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      rw [htot_split]
      have htot_tri := norm_add_le
        ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc a b')) -
          ∫ t in Icc a b', B.E t (TG.x i t) ∂volume)
        ((N : ℝ)⁻¹ • (∑ l : Fin N, probeFieldIntegral (TG.x i) (TG.v i) (fun t => S.Y l t ω) (fun t => S.U l t ω) (R r) (Icc b' b)) -
          ∫ t in Icc b' b, B.E t (TG.x i t) ∂volume)
      have hsum_bd : (32 * Cconc * Cs + 5 * Cconc + B.L0 + 1) * R r * probeLog N * probeH N +
            R r * probeLog N * probeH N ≤ Cwin * R r * probeLog N * probeH N := by
        have hmul := mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ R r * probeLog N * probeH N)
        linarith
      linarith

end
end CoulombR12.Detail
