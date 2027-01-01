import CoulombR12.Hard.Kepler
import CoulombR12.Hard.Budget
import CoulombR12.Hard.Force

/-! From the actual total weight to a prediction on the physical
prefix. Constants for the cell cover are fixed before the N threshold. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages


set_option maxHeartbeats 2400000 in
/-- Hard-edge prediction with the actual weight threshold. The constants
in the hypotheses are fixed before selecting the threshold in N. -/
theorem from_weight
    {T A₀ R Cw Θ c C Cq D₀ C₇ R₀ U V ℓ : ℝ}
    (hT : 0 < T) (hA₀ : 0 < A₀) (hCw : 0 < Cw) (hΘ : 0 ≤ Θ)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) (hD₀ : 0 ≤ D₀)
    (hC₇ : 0 ≤ C₇) (hR₀ : 1 ≤ R₀) (hu : 0 < U) (lp : 0 < ℓ) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {S : GroupSystem k} {i j : Fin k}
      (F : Profile S i j) (P : IsolatedPair),
      N₀ ≤ S.N → 3 ≤ S.N → P.s ≤ T → P.s ≤ 1 →
      P.s = S.t₁ → P.N = S.N → P.D₀ = D₀ → F.c = c → F.C = C → F.Cq = Cq →
      F.p ≤ R → F.K₂ = U → F.K₃ = V → F.lag = ℓ → F.ss ≤ 1 →
      (Cq / c) ^ 2 + (2 / T) * U * R +
        (Cq * (1 + Real.log Cq) ^ 2) * V * (2 + Real.log Cq) ^ 2 ≤ Cw →
      pulseTheta S.N F.p F.Q ≤ Θ →
      S.N ^ (7 / 10 : ℝ) < S.totalWeight i j T A₀ →
      (∀ t ∈ Icc 0 P.s, P.r t = S.r i j t) →
      (∀ t ∈ Icc 0 P.s, ‖P.g t‖ ≤ S.N ^ (-(3 / 10 : ℝ))) →
      ∀ a ∈ Icc 0 P.s, P.v a = S.vRel i j a → P.rawPhaseScale a ≤ R₀ →
      S.r i j a ≤ C₇ * F.p →
      let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
      let c₁ := (16 * Cq ^ 2)⁻¹
      let H := S.N ^ (-(1 / 4 : ℝ))
      ∃ Z : KeplerSolution, Z.T = T ∧ Z.N = S.N ∧ Z.z a = P.y a ∧ Z.v a = P.v a ∧
        (∫ t in (0 : ℝ)..T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * F.Q ∧
        (∫ t in (0 : ℝ)..P.s, P.N⁻¹ * ‖coulombK (P.y t) - coulombK (Z.z t)‖) ≤
          S.N ^ (-(1 / 8 : ℝ)) ∧
        (a + H ≤ T →
          (c₁ / (4 * C₁)) * F.Q ≤ ‖Z.v (a + H)‖ ∧
          (∫ t in (a + H)..T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
        (H ≤ a →
          (c₁ / (4 * C₁)) * F.Q ≤ ‖Z.v (a - H)‖ ∧
          (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) := by
  let B := 1 + C₇ / c
  let ccore := c / B
  let Ccore := C * B
  let c₁ := (16 * Cq ^ 2)⁻¹
  let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
  let cpin := min (1 / (2 * Cq)) (c₁ / (4 * C₁))
  let Mmax := 24 * (ccore ^ 3)⁻¹ * Θ
  let Ctail := (2 * C₁ / c₁) ^ 2
  have hCq' : 0 < Cq := zero_lt_one.trans_le hCq
  have hB : 0 < B := by dsimp [B]; positivity
  have hcc : 0 < ccore := by dsimp [ccore]; positivity
  have hCc : 0 ≤ Ccore := by dsimp [Ccore]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hcC : c₁ ≤ 4 * C₁ ^ 2 := by
    have hL : (1 : ℝ) ≤ 16 * Cq ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hCq]
    have hc' : c₁ ≤ 1 := (inv_le_one₀ (by positivity : 0 < 16 * Cq ^ 2)).2 hL
    have hC' : 1 ≤ C₁ := by dsimp [C₁]; nlinarith [sq_nonneg (R₀ * Cq)]
    nlinarith only [hc', one_le_pow₀ (n := 2) hC']
  have hcp : 0 < cpin := lt_min (by positivity) (by positivity)
  have hMmax : 0 ≤ Mmax := by dsimp [Mmax]; positivity
  have hTail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  have hpower := hardpredict_eventually_power_inputs (hCw.trans_le (le_max_left Cw Θ)) hA₀
  have hcore := core_budget hC₇ hcp hcc
    (mul_nonneg hD₀ hCc) hMmax hTail (div_pos hu hcc).le
  have hlag := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).eventually (gt_mem_nhds lp)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hlag.and (hpower.and hcore))
  refine ⟨N₀, ?_⟩
  intro k S i j F P hNlarge hN3 hsT hs₁ hs hN hPD hFc hFC hFq hpR hU hV hlagEq hss hwC htheta hw hrEq hg a ha hva hraw hpin
  dsimp only
  let H := S.N ^ (-(1 / 4 : ℝ))
  let G := S.N ^ (-(3 / 10 : ℝ))
  let M := 24 * (ccore ^ 3)⁻¹ * pulseTheta S.N F.p F.Q
  let E := 2 * G + (D₀ * Ccore) * (F.p + F.Q * H) * H
  have hN0 := S.hN
  have hN1 : 1 ≤ S.N := by linarith
  have hh : 0 < H := Real.rpow_pos_of_pos hN0 _
  have hG : 0 ≤ G := Real.rpow_nonneg hN0.le _
  have hH1 : H ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hN1 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  have hQ := F.hQ
  have hp := F.p_pos
  have hM : 0 ≤ M := by dsimp [M, pulseTheta]; positivity
  have hMle : M ≤ Mmax :=
    mul_le_mul_of_nonneg_left htheta (by positivity)
  have hsT' : S.t₁ ≤ T := hs ▸ hsT
  have hc' : (F.Cq / F.c) ^ 2 + (2 / T) * F.K₂ * R +
      F.qFactor * F.K₃ * (2 + Real.log F.Cq) ^ 2 ≤ max Cw Θ := by
    unfold Profile.qFactor
    rw [hFc, hFq,hU,hV]
    exact hwC.trans (le_max_left ..)
  have htheta' := htheta.trans (le_max_right Cw Θ)
  obtain ⟨_, _, hqP, hpP⟩ := F.hardpredict_scales hT hA₀ hN3 hsT' hpR
    (hCw.trans_le (le_max_left ..)) hc' hw htheta'
  obtain ⟨hpP', hqP'⟩ := (hN₀ S.N hNlarge).2.1 F.p F.Q hpP hqP
  obtain ⟨hpin', hsmall, hforce⟩ := (hN₀ S.N hNlarge).2.2 hp hQ F.hQ1 hM hMle hpP' hqP'
  have hpinSide : C₇ * F.p ≤ (c₁ / (4 * C₁)) * H * F.Q :=
    hpin'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right ..) hh.le) hQ.le)
  have hpinEnergy : P.r a ≤ F.Q / (2 * F.Cq) := by
    rw [hrEq a ha, hFq]
    refine (hpin.trans hpin').trans ?_
    have hcp' : cpin * H ≤ 1 / (2 * Cq) :=
      (mul_le_mul_of_nonneg_left hH1 hcp.le).trans_eq (mul_one _)
        |>.trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_right hcp' hQ.le).trans_eq (by ring)
  obtain ⟨Z, hZT, hZNP, hz, hv, hEn, hvel, hImpulse⟩ :=
    F.exists_kepler_at_pin P hsT ha hs hN (hrEq a ha) hva hR₀ hraw hpinEnergy
  have hsideV (t : ℝ) (ht : t ∈ Icc 0 Z.T) : ‖Z.v t‖ ≤ C₁ * F.Q := by
    simpa only [hFq] using hvel t (hZT ▸ ht)
  have hEn' : c₁ * F.Q ^ 2 ≤ Z.energy a := by simpa only [hFq] using hEn
  have hzPin : ‖Z.z a‖ ≤ C₇ * F.p := by rw [hz, ← IsolatedPair.r, hrEq a ha]; exact hpin
  have haZ : a ∈ Icc 0 Z.T := hZT.symm ▸ ⟨ha.1, ha.2.trans hsT⟩
  have hZNS : Z.N = S.N := hZNP.trans hN
  have hprefix :=
    F.hardpredict_force_on_prefix P Z hs hN hZNP hrEq (hZT.symm ▸ hsT) hs₁ ha hh hG hg
      hc₁ hC₁ hcC hEn' hsideV hpin hpinSide hss hN1 hqP' rfl
        (by rw [hlagEq]; exact (hN₀ S.N hNlarge).1.le) hz.symm hv.symm
  rw [hFc, hFC, hPD, hN,hU] at hprefix
  have hforce' := (hprefix hsmall).trans hforce
  have htailShape : (S.N * F.Q ^ 2 * H)⁻¹ ≤ H := by
    have hq₂ := pow_le_pow_left₀ (inv_nonneg.mpr hQ.le) hqP' 2
    have hexp : (S.N ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = S.N ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; norm_num
    rw [inv_pow, hexp] at hq₂
    calc
      _ = (S.N⁻¹ * H⁻¹) * (F.Q ^ 2)⁻¹ := by simp only [mul_inv]; ring
      _ ≤ (S.N⁻¹ * H⁻¹) * S.N ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hq₂ (by positivity)
      _ = S.N ^ (-(5 / 12 : ℝ)) := by
        dsimp only [H]
        rw [← Real.rpow_neg_one, Real.rpow_neg hN0.le (1 / 4 : ℝ), inv_inv,
          ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  refine ⟨Z, hZT, hZNS, hz, hv, by simpa only [hFq] using hImpulse, ?_, ?_, ?_⟩
  · simpa only [hN] using hforce'
  · intro ht
    obtain ⟨hvel, htail⟩ := Z.lemma_2_3_hardpredict_side_right haZ hh hQ hp hc₁ hC₁ hC₇ hcC
      hEn' hsideV hzPin hpinSide (hZT.symm ▸ ht)
    rw [hZT] at htail
    rw [hZNS]
    rw [hZNS] at htail
    exact ⟨(hvel _ ⟨le_rfl, hZT.symm ▸ ht⟩).2,
      htail.trans (show (2 * C₁ / c₁) ^ 2 / (S.N * F.Q ^ 2 * H) ≤ (2 * C₁ / c₁) ^ 2 * H from by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left htailShape (sq_nonneg _))⟩
  · intro ht
    obtain ⟨hvel, htail⟩ := Z.lemma_2_3_hardpredict_side_left haZ hh hQ hp hc₁ hC₁ hC₇ hcC
      hEn' hsideV hzPin hpinSide ht
    rw [hZNS] at htail
    rw [hZNS]
    exact ⟨(hvel _ ⟨sub_nonneg.mpr ht, le_rfl⟩).2,
      htail.trans (show (2 * C₁ / c₁) ^ 2 / (S.N * F.Q ^ 2 * H) ≤ (2 * C₁ / c₁) ^ 2 * H from by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left htailShape (sq_nonneg _))⟩
end Passages
end
end CoulombR12
