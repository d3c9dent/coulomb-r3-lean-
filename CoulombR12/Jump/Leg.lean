import CoulombR3.Section2.RoughOutVelocity

/-! Signed corrected-leg estimates from ATG RoughOutVelocity. They are needed separately because the two sides may now differ. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

private theorem roughHard_compare_forward {a b τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hab : a ≤ b) (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (hin : ∀ t ∈ Icc a b, |t - τ| ≤ H → ‖g t‖ ≤ K)
    (hout : ∀ t ∈ Icc a b, H < |t - τ| → ‖g t‖ ≤ K * H)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ ≤ A) :
    ‖Z.x b - Y.x b‖ + ‖Z.v b + g b - Y.v b‖ ≤
      (A + K * H * (b - a + 2)) * Real.exp ((b - a) * (1 + L)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine roughHard_leg_stability_integrable hab hL
    (by positivity : 0 ≤ A + K * H * (b - a + 2))
    Z.continuous_x Y.continuous_x (Z.continuous_v.add hg) Y.continuous_v hg.neg
    ((Z.field_integrable a ha b hb).sub (Y.field_integrable a ha b hb))
    (fun t ht => hLip t ht _ _) ?_ ?_ ?_ b hb
  · intro t ht
    have hsub := uIcc_subset_Icc ha ht
    have hi : IntervalIntegrable Z.v volume a t := (Z.continuous_v.mono hsub).intervalIntegrable
    have hj : IntervalIntegrable Y.v volume a t := (Y.continuous_v.mono hsub).intervalIntegrable
    change _ = ∫ u in a..t, (Z.v u + g u - Y.v u) + -g u
    rw [show (fun u => (Z.v u + g u - Y.v u) + -g u) = (fun u => Z.v u - Y.v u) by
      funext u; abel]
    rw [intervalIntegral.integral_sub hi hj, ← Z.x_equation a ha t ht, ← Y.x_equation a ha t ht]
    abel
  · intro t ht
    have hY : Y.v t - Y.v a = ∫ u in a..t, field u (Y.x u) := by
      simpa only [Pi.zero_apply, add_zero] using Y.v_equation a ha t ht
    change (Z.v t + g t - Y.v t) - (Z.v a + g a - Y.v a) = _
    rw [intervalIntegral.integral_sub (Z.field_integrable a ha t ht) (Y.field_integrable a ha t ht),
      ← hcorrect a ha t ht, ← hY]
    abel
  · intro t ht
    change ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ + (∫ u in a..t, ‖-g u‖) ≤ _
    simp only [norm_neg]
    exact add_le_add hstart (roughHard_core_budget hab hH hK hg.norm hout hin t ht)
private theorem roughHard_compare_backward {a b τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hab : a ≤ b) (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (hin : ∀ t ∈ Icc a b, |t - τ| ≤ H → ‖g t‖ ≤ K)
    (hout : ∀ t ∈ Icc a b, H < |t - τ| → ‖g t‖ ≤ K * H)
    (hstart : ‖Z.x b - Y.x b‖ + ‖Z.v b + g b - Y.v b‖ ≤ A) :
    ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ ≤
      (A + K * H * (b - a + 2)) * Real.exp ((b - a) * (1 + L)) := by
  let ρ (t : ℝ) := a + b - t
  have hr : MapsTo ρ (Icc a b) (Icc a b) := fun t ht =>
    ⟨by dsimp [ρ]; linarith [ht.2], by dsimp [ρ]; linarith [ht.1]⟩
  have hc : Continuous ρ := continuous_const.sub continuous_id
  have hdist (t : ℝ) : |t - (a + b - τ)| = |ρ t - τ| := by
    rw [show t - (a + b - τ) = -(ρ t - τ) by dsimp [ρ]; ring, abs_neg]
  have hh := roughHard_compare_forward (τ := a + b - τ) hab hH hL hK hA
    Z.reverse Y.reverse (fun t ht => hLip _ (hr ht)) (fun t => -g (ρ t))
    (hg.comp hc.continuousOn hr).neg ?_ ?_ ?_ ?_
  · change ‖Z.x (ρ b) - Y.x (ρ b)‖ + ‖-Z.v (ρ b) + -g (ρ b) - -Y.v (ρ b)‖ ≤ _ at hh
    rw [show ρ b = a by dsimp [ρ]; ring, show -Z.v a + -g a - -Y.v a =
      -(Z.v a + g a - Y.v a) by abel, norm_neg] at hh
    exact hh
  · intro u hu v hv
    change (-Z.v (ρ v) + -g (ρ v)) - (-Z.v (ρ u) + -g (ρ u)) =
      ∫ t in u..v, (fun s => field s (Z.x s)) (a + b - t)
    rw [intervalIntegral.integral_comp_sub_left (fun s => field s (Z.x s)), ← hcorrect _ (hr hv) _ (hr hu)]
    abel
  · intro t ht h
    rw [hdist] at h
    simpa only [norm_neg] using hin _ (hr ht) h
  · intro t ht h
    rw [hdist] at h
    simpa only [norm_neg] using hout _ (hr ht) h
  · change ‖Z.x (ρ a) - Y.x (ρ a)‖ + ‖-Z.v (ρ a) + -g (ρ a) - -Y.v (ρ a)‖ ≤ _
    rw [show ρ a = b by dsimp [ρ]; ring, show -Z.v b + -g b - -Y.v b =
      -(Z.v b + g b - Y.v b) by abel, norm_neg]
    exact hstart
set_option maxHeartbeats 2500000 in
theorem corrected {a b j τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (uIcc a b) field force) (Y : RoughLeg (uIcc a b) field 0)
    (hj : j ∈ uIcc a b) (hi : IntegrableOn force (uIcc a b))
    (hLip : ∀ t ∈ uIcc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (hin : ∀ t ∈ uIcc a b, |t - τ| ≤ H → ‖∫ u in t..j, force u‖ ≤ K)
    (hout : ∀ t ∈ uIcc a b, H < |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + (∫ u in a..j, force u) - Y.v a‖ ≤ A) :
    ‖Z.x b - Y.x b‖ + ‖Z.v b + (∫ u in b..j, force u) - Y.v b‖ ≤
      (A + K * H * (|b - a| + 2)) * Real.exp (|b - a| * (1 + L)) := by
  let g (t : ℝ) := ∫ u in t..j, force u
  have hg : ContinuousOn g (uIcc a b) := by
    have hconst : ContinuousOn (fun _ : ℝ => ∫ u in a..j, force u) (uIcc a b) :=
      continuousOn_const
    refine (hconst.sub (intervalIntegral.continuousOn_primitive_interval hi)).congr ?_
    intro t ht
    exact (intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hj)).intervalIntegrable
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ht)).intervalIntegrable).symm
  have hi' (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      IntervalIntegrable force volume x y :=
    (hi.mono_set (uIcc_subset_uIcc hx hy)).intervalIntegrable
  have hcorrect : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u) := by
    intro s hs t ht
    have hvel := Z.v_equation s hs t ht
    rw [intervalIntegral.integral_add (Z.field_integrable s hs t ht) (hi' s t hs ht)] at hvel
    have he := intervalIntegral.integral_add_adjacent_intervals (hi' s t hs ht) (hi' t j ht hj)
    calc
      _ = (Z.v t - Z.v s) + ((∫ u in t..j, force u) - ∫ u in s..j, force u) := by
        dsimp [g]
        abel
      _ = _ := by rw [hvel, ← he]; abel
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ uIcc a b := (uIcc_of_le hab).symm ▸ subset_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact roughHard_compare_forward hab hH hL hK hA (Z.restrict hsub) (Y.restrict hsub)
      (fun t ht => hLip t (hsub ht)) g (hg.mono hsub)
      (fun s hs t ht => hcorrect s (hsub hs) t (hsub ht))
      (fun t ht => hin t (hsub ht)) (fun t ht => hout t (hsub ht)) hstart
  · have hsub : Icc b a ⊆ uIcc a b := (uIcc_of_ge hba).symm ▸ subset_rfl
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact roughHard_compare_backward hba hH hL hK hA (Z.restrict hsub) (Y.restrict hsub)
      (fun t ht => hLip t (hsub ht)) g (hg.mono hsub)
      (fun s hs t ht => hcorrect s (hsub hs) t (hsub ht))
      (fun t ht => hin t (hsub ht)) (fun t ht => hout t (hsub ht)) hstart

set_option maxHeartbeats 1400000 in
theorem impulse {a b j t τ H K : ℝ} {force : ℝ → R3}
    (hi : IntegrableOn force (Icc a b)) (hj : j ∈ Icc a b) (ht : t ∈ Icc a b)
    (hK : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (hside : j = τ + H ∧ τ ≤ t ∨ j = τ - H ∧ t ≤ τ) :
    ‖∫ u in t..j, force u‖ ≤ K ∧
      (H ≤ |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H) := by
  have hsub := (uIoc_subset_uIcc (a := t) (b := j)).trans (uIcc_subset_Icc ht hj)
  have hnorm : ‖∫ u in t..j, force u‖ ≤ ∫ u in uIoc t j, ‖force u‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hnormi : IntegrableOn (fun u => ‖force u‖) (Icc a b) := hi.norm
  have hnn (S : Set ℝ) := ae_of_all (volume.restrict S) fun u => norm_nonneg (force u)
  refine ⟨hnorm.trans ((setIntegral_mono_set hnormi (hnn _) (Filter.Eventually.of_forall hsub)).trans hK), ?_⟩
  intro hfar
  have hsub' : uIoc t j ⊆ {u ∈ Icc a b | H ≤ |u - τ|} := by
    intro u hu
    refine ⟨hsub hu, ?_⟩
    rcases hside with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hτ)] at hfar
      have hh : τ + H ≤ t := by linarith
      have hu' := (uIoc_of_ge hh ▸ hu).1
      exact le_trans (by linarith) (le_abs_self (u - τ))
    · rw [abs_of_nonpos (sub_nonpos.mpr hτ), neg_sub] at hfar
      have hh : t ≤ τ - H := by linarith
      have hu' := (uIoc_of_le hh ▸ hu).2
      exact le_trans (by linarith) (neg_le_abs (u - τ))
  have hi_tail : IntegrableOn (fun u => ‖force u‖)
      {u ∈ Icc a b | H ≤ |u - τ|} := hnormi.mono_set (fun _ hx => hx.1)
  exact hnorm.trans ((setIntegral_mono_set hi_tail (hnn _)
    (Filter.Eventually.of_forall hsub')).trans htail)

end
end CoulombR12.Jump
