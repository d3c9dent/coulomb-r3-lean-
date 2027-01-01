import CoulombR12.Hard.Core
import CoulombR12.Hard.Outer

/-! Assemble the two outer estimates and the core. The true outer
impulse uses all cells, while the Kepler sides use their exact energy. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} (F : Profile S i j)


theorem hardpredict_force_on_prefix
    (P : IsolatedPair) (Z : KeplerSolution)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (hNZ : Z.N = P.N)
    (hrEq : ∀ t ∈ Icc 0 P.s, P.r t = S.r i j t)
    (hsZ : P.s ≤ Z.T) (hs₁ : P.s ≤ 1)
    {a C₇ H G₀ c₁ C₁ : ℝ} (ha : a ∈ Icc 0 P.s) (hH : 0 < H)
    (hG₀ : 0 ≤ G₀) (hg : ∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ G₀)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hcC : c₁ ≤ 4 * C₁ ^ 2)
    (hEn : c₁ * F.Q ^ 2 ≤ Z.energy a)
    (hv : ∀ t ∈ Icc 0 Z.T, ‖Z.v t‖ ≤ C₁ * F.Q)
    (hpin : S.r i j a ≤ C₇ * F.p) (hsmallPin : C₇ * F.p ≤ (c₁ / (4 * C₁)) * H * F.Q)
    (hss : F.ss ≤ 1) (hn : 1 ≤ S.N) (hq : F.Q⁻¹ ≤ S.N ^ (1/6:ℝ))
    (hh : H = S.N ^ (-(1/4:ℝ))) (short : H ≤ F.lag)
    (hya : P.y a = Z.z a) (hva : P.v a = Z.v a) :
    let B := 1 + C₇ / F.c
    let c := F.c / B
    let C := F.C * B
    let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
    let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
    (1 + M * Real.exp M) * E < c * F.Q / 2 →
    (∫ t in (0 : ℝ)..P.s, P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖) ≤
      M * Real.exp M * E + 2 * (F.K₂ / c * S.N ^ (-(3/10:ℝ)) + (2 * C₁ / c₁) ^ 2 / (P.N * F.Q ^ 2 * H)) := by
  dsimp only
  let B := 1 + C₇ / F.c
  let c := F.c / B
  let C := F.C * B
  let M := 24 * (c ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G₀ + P.D₀ * C * (F.p + F.Q * H) * H
  let l := max 0 (a - H)
  let b := min P.s (a + H)
  intro hsmall
  have hN' := P.hN
  have hQ := F.hQ
  have hp := F.p_pos
  have hc' := F.hc
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  have haZ : a ∈ Icc 0 Z.T := ⟨ha.1, ha.2.trans hsZ⟩
  have hC₇ : 0 ≤ C₇ :=
    nonneg_of_mul_nonneg_left ((F.hsep a ha').le.trans hpin) hp
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have h0l : 0 ≤ l := le_max_left ..
  have hla : l ≤ a := max_le ha.1 (by linarith)
  have hab : a ≤ b := le_min ha.2 (by linarith)
  have hbs : b ≤ P.s := min_le_left ..
  have hlH : a - l ≤ H := by linarith only [show a - H ≤ l from le_max_right ..]
  have hbH : b - a ≤ H := by linarith only [show b ≤ a + H from min_le_right ..]
  have hlen : b - l ≤ 1 := by linarith only [hbs, h0l, hs₁]
  let f (t : ℝ) := P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖
  have hf : ContinuousOn f (Icc 0 P.s) :=
    continuousOn_const.mul (P.coulombK_y_cont.sub
      (Z.coulombK_z_cont.mono (Icc_subset_Icc le_rfl hsZ))).norm
  have outer {u v : ℝ} (uv : u ≤ v) (sub : Icc u v ⊆ Icc 0 P.s)
      (far : ∀ t ∈ Icc u v, H ≤ |t-a|) :
      (∫ t in u..v, (P.N * P.r t ^ 2)⁻¹) ≤ F.K₂ / c * S.N ^ (-(3/10:ℝ)) := by
    rw [intervalIntegral.integral_of_le uv,← integral_Icc_eq_integral_Ioc]
    have sub' : Icc u v ⊆ Icc 0 S.t₁ := hs ▸ sub
    have g := F.off_pin ha' hpin hss hn hq measurableSet_Icc sub'
      (fun t ht => hh ▸ far t ht)
    refine le_trans (le_of_eq ?_) g
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hN,hrEq t (sub ht)])
  have hzpin : ‖Z.z a‖ ≤ C₇ * F.p := by
    rw [← hya, ← IsolatedPair.r, hrEq a ha]
    exact hpin
  have hc_bound : 0 ≤ F.K₂ / c * S.N ^ (-(3/10:ℝ)) + (2 * C₁ / c₁) ^ 2 / (P.N * F.Q ^ 2 * H) := by positivity [F.pos₂,S.hN]
  have hleft : (∫ t in (0 : ℝ)..l, f t) ≤ F.K₂ / c * S.N ^ (-(3/10:ℝ)) + (2 * C₁ / c₁) ^ 2 / (P.N * F.Q ^ 2 * H) := by
    by_cases haH : H ≤ a
    · have hl' : l = a - H := max_eq_right (sub_nonneg.mpr haH)
      rw [hl']
      have hsub : Icc 0 (a - H) ⊆ Icc 0 P.s := Icc_subset_Icc le_rfl (by linarith [ha.2])
      have hybound := outer (sub_nonneg.mpr haH) hsub (fun t ht =>
        (by linarith [ht.2,neg_le_abs (t-a)]))
      have hzbound := (Z.lemma_2_3_hardpredict_side_left haZ hH hQ hp hc₁ hC₁ hC₇ hcC
        hEn hv hzpin hsmallPin haH).2
      have hZsub : Icc 0 (a - H) ⊆ Icc 0 Z.T := hsub.trans (Icc_subset_Icc le_rfl hsZ)
      have hcy : ContinuousOn (fun t => (P.N * P.r t ^ 2)⁻¹) (Icc 0 (a - H)) :=
        (continuousOn_const.mul ((P.r_cont.mono hsub).pow 2)).inv₀
          (fun t ht => (mul_pos P.hN (pow_pos (P.r_pos (hsub ht)) 2)).ne')
      have hcz : ContinuousOn (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) (Icc 0 (a - H)) :=
        (continuousOn_const.mul ((Z.hz_cont.mono hZsub).norm.pow 2)).inv₀
          (fun t ht => (mul_pos Z.hN (pow_pos (Z.hz_pos t (hZsub ht)) 2)).ne')
      have hmono : (∫ t in (0 : ℝ)..(a - H), f t) ≤
          ∫ t in (0 : ℝ)..(a - H), (P.N * P.r t ^ 2)⁻¹ + (Z.N * ‖Z.z t‖ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on (sub_nonneg.mpr haH)
        ((hf.mono hsub).intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        ((hcy.add hcz).intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        (fun t _ => by
          simpa only [f, hNZ, IsolatedPair.r, mul_inv, ← mul_add, norm_coulombK] using
            mul_le_mul_of_nonneg_left (norm_sub_le (coulombK (P.y t)) (coulombK (Z.z t))) (inv_nonneg.mpr hN'.le))
      rw [intervalIntegral.integral_add (hcy.intervalIntegrable_of_Icc (sub_nonneg.mpr haH))
        (hcz.intervalIntegrable_of_Icc (sub_nonneg.mpr haH))] at hmono
      rw [hNZ] at hzbound hmono
      exact (hmono.trans (add_le_add hybound hzbound))
    · rw [show l = 0 from max_eq_left (by linarith), intervalIntegral.integral_same]
      exact hc_bound
  have hright : (∫ t in b..P.s, f t) ≤ F.K₂ / c * S.N ^ (-(3/10:ℝ)) + (2 * C₁ / c₁) ^ 2 / (P.N * F.Q ^ 2 * H) := by
    by_cases haH : a + H ≤ P.s
    · have hb' : b = a + H := min_eq_right haH
      rw [hb']
      have htime : 0 ≤ a + H := by linarith [ha.1]
      have hsub : Icc (a + H) P.s ⊆ Icc 0 P.s := Icc_subset_Icc htime le_rfl
      have hybound := outer haH hsub (fun t ht => (by linarith [ht.1,le_abs_self (t-a)]))
      have hzbound := (Z.lemma_2_3_hardpredict_side_right haZ hH hQ hp hc₁ hC₁ hC₇ hcC
        hEn hv hzpin hsmallPin (haH.trans hsZ)).2
      have hZsub : Icc (a + H) P.s ⊆ Icc 0 Z.T := Icc_subset_Icc htime hsZ
      have hcy : ContinuousOn (fun t => (P.N * P.r t ^ 2)⁻¹) (Icc (a + H) P.s) :=
        (continuousOn_const.mul ((P.r_cont.mono hsub).pow 2)).inv₀
          (fun t ht => (mul_pos P.hN (pow_pos (P.r_pos (hsub ht)) 2)).ne')
      have hcz : ContinuousOn (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) (Icc (a + H) Z.T) :=
        (continuousOn_const.mul ((Z.hz_cont.mono (Icc_subset_Icc htime le_rfl)).norm.pow 2)).inv₀
          (fun t ht => (mul_pos Z.hN (pow_pos (Z.hz_pos t ⟨htime.trans ht.1, ht.2⟩) 2)).ne')
      have hIntZ : IntervalIntegrable (fun t => (Z.N * ‖Z.z t‖ ^ 2)⁻¹) volume (a + H) Z.T :=
        hcz.intervalIntegrable_of_Icc (haH.trans hsZ)
      have hz' := (intervalIntegral.integral_mono_interval le_rfl haH hsZ
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by positivity [Z.hN])
        hIntZ).trans hzbound
      have hcz' := hcz.mono (Icc_subset_Icc le_rfl hsZ)
      have hmono : (∫ t in (a + H)..P.s, f t) ≤
          ∫ t in (a + H)..P.s, (P.N * P.r t ^ 2)⁻¹ + (Z.N * ‖Z.z t‖ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on haH ((hf.mono hsub).intervalIntegrable_of_Icc haH)
        ((hcy.add hcz').intervalIntegrable_of_Icc haH)
        (fun t _ => by
          simpa only [f, hNZ, IsolatedPair.r, mul_inv, ← mul_add, norm_coulombK] using
            mul_le_mul_of_nonneg_left (norm_sub_le (coulombK (P.y t)) (coulombK (Z.z t))) (inv_nonneg.mpr hN'.le))
      rw [intervalIntegral.integral_add (hcy.intervalIntegrable_of_Icc haH)
        (hcz'.intervalIntegrable_of_Icc haH)] at hmono
      rw [hNZ] at hz' hmono
      exact (hmono.trans (add_le_add hybound hz'))
    · rw [show b = P.s from min_eq_left (le_of_not_ge haH), intervalIntegral.integral_same]
      exact hc_bound
  have hcore := (F.hardpredict_core_of_pin P Z hs hN hNZ hrEq hla hab h0l hbs
    (hbs.trans hsZ) hlen hH.le short hlH hbH hG₀ hg hpin hya hva hsmall).2.2
  have hceq (t : ℝ) : ‖(2 / P.N) • (coulombK (P.y t) - coulombK (Z.z t))‖ = 2 * f t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
    unfold f
    ring
  simp_rw [hceq, intervalIntegral.integral_const_mul] at hcore
  change 2 * (∫ t in l..b, f t) ≤ 2 * (M * Real.exp M * E) at hcore
  have h0b := h0l.trans (hla.trans hab)
  have hfb : IntervalIntegrable f volume b P.s :=
    (hf.mono (Icc_subset_Icc h0b le_rfl)).intervalIntegrable_of_Icc hbs
  have hfl : IntervalIntegrable f volume 0 l :=
    (hf.mono (Icc_subset_Icc le_rfl (hla.trans ha.2))).intervalIntegrable_of_Icc h0l
  have hfc : IntervalIntegrable f volume l b :=
    (hf.mono (Icc_subset_Icc h0l hbs)).intervalIntegrable_of_Icc (hla.trans hab)
  change (∫ t in (0 : ℝ)..P.s, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfl.trans hfc) hfb,
    ← intervalIntegral.integral_add_adjacent_intervals hfl hfc]
  change _ ≤ M * Real.exp M * E + 2 * (F.K₂ / c * S.N ^ (-(3/10:ℝ)) + (2 * C₁ / c₁) ^ 2 / (P.N * F.Q ^ 2 * H))
  linarith only [hleft, hright, hcore]

end Profile
end Passages
end
end CoulombR12
