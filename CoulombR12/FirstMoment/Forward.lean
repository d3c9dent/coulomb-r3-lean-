import CoulombR3.Section1.FirstMomentAC

/-! First line of eq:firstmoment on any interval, with explicit constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FirstMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval

/-- The M_a bound does not use a bound on the integration length.
This is the first part of the ATG first-moment argument in isolation. -/
theorem forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {a b C E₀ : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀)
    {x v g F : ℝ → E} {b_wt : ℝ → ℝ}
    (hv_int : IntervalIntegrable v volume a b)
    (hF_int : IntervalIntegrable F volume a b)
    (hb_int : IntervalIntegrable b_wt volume a b)
    (hb_nn : ∀ t ∈ Icc a b, 0 ≤ b_wt t)
    (hx_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, x t - x s = ∫ u in s..t, v u)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + (g t - g a) + ∫ u in a..t, F u)
    (hF_le : ∀ t ∈ Icc a b, ‖F t‖ ≤ b_wt t * ‖x t‖)
    (hE₀_bound : ∀ t ∈ Icc a b, ‖v a‖ + ‖g t - g a‖ ≤ E₀) :
    let B : ℝ := ∫ t in a..b, b_wt t
    -- Line 1 of \eqref{eq:firstmoment}: `M_a ≤ C`
    ((∫ t in a..b, |t - a| * b_wt t ≤ C) →
      (∀ t ∈ Icc a b, ‖v t‖ ≤ (1 + C * Real.exp C) * E₀ + Real.exp C * B * ‖x a‖) ∧
      (∫ t in a..b, ‖F t‖ ≤ C * Real.exp C * E₀ + Real.exp C * B * ‖x a‖)) := by
  intro B
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab hb_nn
  -- Helper for Line 1 on any subinterval `[a₁, b₁] ⊆ [a, b]` with `v` bounded by `E₁ + ∫_{a₁}^t ‖F‖`.
  have hline1 : ∀ {a₁ b₁ E₁ : ℝ}, a₁ ≤ b₁ → a₁ ∈ Icc a b → b₁ ∈ Icc a b → 0 ≤ E₁ →
      (∀ t ∈ Icc a₁ b₁, ‖v t‖ ≤ E₁ + ∫ u in a₁..t, ‖F u‖) →
      (∫ t in a₁..b₁, |t - a₁| * b_wt t ≤ C) →
      (∀ t ∈ Icc a₁ b₁, ‖v t‖ ≤ (1 + C * Real.exp C) * E₁ + Real.exp C * (∫ u in a₁..b₁, b_wt u) * ‖x a₁‖) ∧
      (∫ t in a₁..b₁, ‖F t‖ ≤ C * Real.exp C * E₁ + Real.exp C * (∫ u in a₁..b₁, b_wt u) * ‖x a₁‖) := by
    intro a₁ b₁ E₁ ha₁b₁ ha₁ hb₁ hE₁ hv_le hMa
    have hsub : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha₁.1 hb₁.2
    let B₁ : ℝ := ∫ t in a₁..b₁, b_wt t
    let φ : ℝ → ℝ := fun t => ∫ u in a₁..t, ‖F u‖
    have hF_sub : IntervalIntegrable F volume a₁ b₁ :=
      hF_int.mono_set (by rw [uIcc_of_le ha₁b₁, uIcc_of_le hab]; exact hsub)
    have hb_sub : IntervalIntegrable b_wt volume a₁ b₁ :=
      hb_int.mono_set (by rw [uIcc_of_le ha₁b₁, uIcc_of_le hab]; exact hsub)
    have hφ_cont : ContinuousOn φ (Icc a₁ b₁) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hF_sub.norm left_mem_uIcc
      rwa [uIcc_of_le ha₁b₁] at h
    have hφ_mono : ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₁ b₁, s ≤ t → φ s ≤ φ t := by
      intro s hs t ht hst
      unfold φ
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hF_sub.norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => norm_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hst))
    have hx_le : ∀ t ∈ Icc a₁ b₁, ‖x t‖ ≤ ‖x a₁‖ + (t - a₁) * (E₁ + φ t) := by
      intro t ht
      have hdiff := hx_eq a₁ ha₁ t (hsub ht)
      have hv_sub : IntervalIntegrable v volume a₁ t :=
        hv_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc ha₁.1 (ht.2.trans hb₁.2))
      have h1 : ‖x t - x a₁‖ ≤ (t - a₁) * (E₁ + φ t) := by
        rw [hdiff]
        calc ‖∫ u in a₁..t, v u‖
            ≤ ∫ u in a₁..t, ‖v u‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ _u in a₁..t, (E₁ + φ t) :=
              intervalIntegral.integral_mono_on ht.1 hv_sub.norm intervalIntegrable_const fun u hu => by
                have hu1 : u ∈ Icc a₁ b₁ := Icc_subset_Icc le_rfl ht.2 hu
                linarith [hv_le u hu1, hφ_mono u hu1 t ht hu.2]
          _ = (t - a₁) * (E₁ + φ t) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have : x t = x a₁ + (x t - x a₁) := by abel
      rw [this]
      linarith [norm_add_le (x a₁) (x t - x a₁)]
    let w : ℝ → ℝ := fun t => (t - a₁) * b_wt t
    have hw_int : IntervalIntegrable w volume a₁ b₁ := by
      have hcont : ContinuousOn (fun t : ℝ => t - a₁) (uIcc a₁ b₁) := continuousOn_id.sub continuousOn_const
      exact hb_sub.continuousOn_mul hcont
    have hw_nn : ∀ t ∈ Icc a₁ b₁, 0 ≤ w t := fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) (hb_nn t (hsub ht))
    have hwφ_int : IntervalIntegrable (fun t => w t * φ t) volume a₁ b₁ := by
      have hφ_u : ContinuousOn φ (uIcc a₁ b₁) := by rwa [uIcc_of_le ha₁b₁]
      exact hw_int.mul_continuousOn hφ_u
    have hgron_hyp : ∀ t ∈ Icc a₁ b₁, φ t ≤ (B₁ * ‖x a₁‖ + C * E₁) + ∫ s in a₁..t, w s * φ s := by
      intro t ht
      have hF_t : IntervalIntegrable (fun s => ‖F s‖) volume a₁ t :=
        hF_sub.norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hb_t : IntervalIntegrable b_wt volume a₁ t :=
        hb_sub.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hw_t : IntervalIntegrable w volume a₁ t :=
        hw_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hwφ_t : IntervalIntegrable (fun s => w s * φ s) volume a₁ t :=
        hwφ_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ha₁b₁]; exact ht))
      have hrhs_int : IntervalIntegrable
          (fun s => b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s) volume a₁ t :=
        ((hb_t.mul_const _).add (hw_t.mul_const _)).add hwφ_t
      have hmono : φ t ≤ ∫ s in a₁..t, (b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s) := by
        refine intervalIntegral.integral_mono_on ht.1 hF_t hrhs_int fun s hs => ?_
        have hs1 : s ∈ Icc a₁ b₁ := Icc_subset_Icc le_rfl ht.2 hs
        have h1 := (hF_le s (hsub hs1)).trans
          (mul_le_mul_of_nonneg_left (hx_le s hs1) (hb_nn s (hsub hs1)))
        have hcalc : b_wt s * (‖x a₁‖ + (s - a₁) * (E₁ + φ s)) =
            b_wt s * ‖x a₁‖ + w s * E₁ + w s * φ s := by unfold w; ring
        rwa [hcalc] at h1
      rw [intervalIntegral.integral_add ((hb_t.mul_const _).add (hw_t.mul_const _)) hwφ_t,
        intervalIntegral.integral_add (hb_t.mul_const _) (hw_t.mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at hmono
      have hbt_le : ∫ s in a₁..t, b_wt s ≤ B₁ := by
        unfold B₁
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha₁b₁]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mp hb_sub)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hb_nn s (hsub (Ioc_subset_Icc_self hs)))
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
      have hwt_le : ∫ s in a₁..t, w s ≤ C := by
        have h1 : ∫ s in a₁..t, w s ≤ ∫ s in a₁..b₁, w s := by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha₁b₁]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mp hw_int)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hw_nn s (Ioc_subset_Icc_self hs))
            (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
        have h2 : ∫ s in a₁..b₁, w s = ∫ s in a₁..b₁, |s - a₁| * b_wt s := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ha₁b₁] at hs
          simp only [w, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith
      have h1 : (∫ s in a₁..t, b_wt s) * ‖x a₁‖ ≤ B₁ * ‖x a₁‖ :=
        mul_le_mul_of_nonneg_right hbt_le (norm_nonneg _)
      have h2 : (∫ s in a₁..t, w s) * E₁ ≤ C * E₁ :=
        mul_le_mul_of_nonneg_right hwt_le hE₁
      linarith
    have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a₁ b₁, φ t ≤ M :=
      ⟨φ b₁, intervalIntegral.integral_nonneg ha₁b₁ fun _ _ => norm_nonneg _,
        fun t ht => hφ_mono t ht b₁ ⟨ha₁b₁, le_rfl⟩ ht.2⟩
    have hA_nn : 0 ≤ B₁ * ‖x a₁‖ + C * E₁ :=
      add_nonneg (mul_nonneg (intervalIntegral.integral_nonneg ha₁b₁ fun s hs => hb_nn s (hsub hs)) (norm_nonneg _))
        (mul_nonneg hC hE₁)
    have hφ_b₁ : φ b₁ ≤ (B₁ * ‖x a₁‖ + C * E₁) * Real.exp C := by
      have h1 := integral_gronwall ha₁b₁ hA_nn hw_int hw_nn hφ_bdd hwφ_int hgron_hyp b₁ ⟨ha₁b₁, le_rfl⟩
      have h2 : ∫ s in a₁..b₁, w s ≤ C := by
        have heq : ∫ s in a₁..b₁, w s = ∫ s in a₁..b₁, |s - a₁| * b_wt s := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ha₁b₁] at hs; simp only [w, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hA_nn)
    refine ⟨fun t ht => ?_, by linarith⟩
    have h1 := hv_le t ht
    have h2 := hφ_mono t ht b₁ ⟨ha₁b₁, le_rfl⟩ ht.2
    linarith
  -- Deduce Part (1) directly from `hline1`.
  have hv_le_a : ∀ t ∈ Icc a b, ‖v t‖ ≤ E₀ + ∫ u in a..t, ‖F u‖ := by
    intro t ht
    rw [hv_eq t ht]
    calc ‖v a + (g t - g a) + ∫ u in a..t, F u‖
        ≤ ‖v a + (g t - g a)‖ + ‖∫ u in a..t, F u‖ := norm_add_le _ _
      _ ≤ (‖v a‖ + ‖g t - g a‖) + ∫ u in a..t, ‖F u‖ :=
          add_le_add (norm_add_le _ _) (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ E₀ + ∫ u in a..t, ‖F u‖ := add_le_add (hE₀_bound t ht) le_rfl
  exact hline1 hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hE₀ hv_le_a

end
end CoulombR12.FirstMoment
