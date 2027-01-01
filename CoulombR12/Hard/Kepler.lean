import CoulombR12.Hard.Pin
import CoulombR12.Passages.Weights

/-! The Kepler construction uses the pin and reference speed, independently
of the possible multiplicity of the passages. -/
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


set_option maxHeartbeats 1200000 in
/-- A close pin gives a global Kepler comparison on the full time interval
and uniform energy, speed and impulse bounds in units of the pulse speed. -/
theorem exists_kepler_at_pin (P : IsolatedPair) {T a R₀ : ℝ}
    (hsT : P.s ≤ T) (ha : a ∈ Icc 0 P.s) (hs : P.s = S.t₁) (hN : P.N = S.N)
    (hrEq : P.r a = S.r i j a) (hvEq : P.v a = S.vRel i j a)
    (hR₀ : 1 ≤ R₀) (hraw : P.rawPhaseScale a ≤ R₀)
    (hpin : P.r a ≤ F.Q / (2 * F.Cq)) :
    let c₁ := (16 * F.Cq ^ 2)⁻¹
    let C₁ := 1 + 6 * (R₀ * F.Cq) ^ 2
    ∃ Z : KeplerSolution, Z.T = T ∧ Z.N = P.N ∧ Z.z a = P.y a ∧ Z.v a = P.v a ∧
      c₁ * F.Q ^ 2 ≤ Z.energy a ∧
      (∀ t ∈ Icc 0 T, ‖Z.v t‖ ≤ C₁ * F.Q) ∧
      (∫ u in (0 : ℝ)..T, (Z.N * ‖Z.z u‖ ^ 2)⁻¹) ≤ C₁ * F.Q := by
  dsimp only
  let c₁ := (16 * F.Cq ^ 2)⁻¹
  let C₁ := 1 + 6 * (R₀ * F.Cq) ^ 2
  have hr := P.r_pos ha
  have hya : P.y a ≠ 0 := norm_pos_iff.mp hr
  have haT : a ∈ Icc 0 T := ⟨ha.1, ha.2.trans hsT⟩
  obtain ⟨Z, hZT, hZN, hz, hv⟩ := KeplerSolution.exists_from_pin P.hN haT hya (P.v a)
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hN' := P.hN
  have hR : 0 < R₀ := zero_lt_one.trans_le hR₀
  have ha' : a ∈ Icc 0 S.t₁ := hs ▸ ha
  let j₀ := (Real.sqrt (P.N * P.r a))⁻¹
  have hj : 0 ≤ j₀ := by dsimp [j₀]; positivity
  have hj₂ : j₀ ^ 2 = (P.N * P.r a)⁻¹ := by
    dsimp [j₀]
    rw [inv_pow, Real.sq_sqrt (mul_nonneg P.hN.le hr.le)]
  have hq : P.phaseScale a = S.qScale i j a := by
    simp only [IsolatedPair.phaseScale, IsolatedPair.rawPhaseScale, GroupSystem.qScale, hrEq, hvEq, hN]
  have hqlo : F.Q / F.Cq ≤ P.rawPhaseScale a :=
    ((F.hq a ha').1.trans_eq hq.symm).trans (min_le_right ..)
  have hqhi : P.rawPhaseScale a ≤ (R₀ * F.Cq) * F.Q := by
    have h : P.rawPhaseScale a ≤ R₀ * P.phaseScale a := by
      by_cases hcase : P.rawPhaseScale a ≤ 1
      · rw [IsolatedPair.phaseScale, min_eq_right hcase]
        exact le_mul_of_one_le_left (hr.le.trans (by
          change P.r a ≤ P.r a + ‖P.v a‖ + j₀
          linarith only [hj, norm_nonneg (P.v a)])) hR₀
      · rw [IsolatedPair.phaseScale, min_eq_left (le_of_not_ge hcase), mul_one]
        exact hraw
    rw [hq] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (F.hq a ha').2 hR.le)).trans_eq (by ring)
  have he : Z.energy a = (1 / 2 : ℝ) * ‖P.v a‖ ^ 2 + 2 * j₀ ^ 2 := by
    rw [KeplerSolution.energy, hv, hz, hZN, hj₂, div_eq_mul_inv 2]
    rfl
  have heLow : c₁ * F.Q ^ 2 ≤ Z.energy a := by
    have hL : F.Q / (2 * F.Cq) ≤ ‖P.v a‖ + j₀ := by
      change F.Q / F.Cq ≤ P.r a + ‖P.v a‖ + j₀ at hqlo
      have h : F.Q / F.Cq = 2 * (F.Q / (2 * F.Cq)) := by ring
      linarith only [hqlo, hpin, h]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ F.Q / (2 * F.Cq)) hL 2
    have heq : c₁ * F.Q ^ 2 = (1 / 4 : ℝ) * (F.Q / (2 * F.Cq)) ^ 2 := by
      unfold c₁
      ring
    rw [he, heq]
    nlinarith only [hsq, sq_nonneg (‖P.v a‖ - j₀), sq_nonneg j₀]
  have heHi : Z.energy a ≤ 3 * (R₀ * F.Cq) ^ 2 * F.Q ^ 2 := by
    change P.r a + ‖P.v a‖ + j₀ ≤ (R₀ * F.Cq) * F.Q at hqhi
    have hv' : ‖P.v a‖ ≤ (R₀ * F.Cq) * F.Q := by linarith only [hqhi, hr.le, hj]
    have hj' : j₀ ≤ (R₀ * F.Cq) * F.Q := by linarith only [hqhi, hr.le, norm_nonneg (P.v a)]
    rw [he]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv' 2, pow_le_pow_left₀ hj hj' 2,
      sq_nonneg (R₀ * F.Cq * F.Q)]
  have hvel : Real.sqrt (2 * Z.energy a) ≤ C₁ * F.Q := by
    have hC : 0 ≤ C₁ * F.Q := by dsimp [C₁]; positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hC, ?_⟩
    rw [mul_pow]
    exact (show 2 * Z.energy a ≤ (6 * (R₀ * F.Cq) ^ 2) * F.Q ^ 2 by linarith only [heHi]).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₁]; nlinarith [sq_nonneg (6 * (R₀ * F.Cq) ^ 2)]) (sq_nonneg F.Q))
  have haZ : a ∈ Icc 0 Z.T := hZT.symm ▸ haT
  exact ⟨Z, hZT, hZN, hz, hv, heLow,
    fun t ht => (Z.norm_v_le_sqrt_energy haZ (hZT.symm ▸ ht)).trans hvel,
    (by rw [← hZT]; exact (Z.total_impulse_le haZ).trans hvel)⟩

theorem hardpredict_scales {T A₀ R C : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ S.N) (hsT : S.t₁ ≤ T) (hR : F.p ≤ R) (hC : 0 < C)
    (hbound : (F.Cq / F.c) ^ 2 + (2 / T) * F.K₂ * R +
      F.qFactor * F.K₃ * (2 + Real.log F.Cq) ^ 2 ≤ C)
    (hw : S.N ^ (7 / 10 : ℝ) < S.totalWeight i j T A₀)
    (hθ : pulseTheta S.N F.p F.Q ≤ C) :
    F.p * F.Q ≤ Real.sqrt (C * Real.log S.N / A₀) * S.N ^ (-(17 / 20 : ℝ)) ∧
    1 / C ≤ S.N * F.p * F.Q ^ 2 ∧
    F.Q⁻¹ ≤ C * Real.sqrt (C * Real.log S.N / A₀) * S.N ^ (3 / 20 : ℝ) ∧
    F.p ≤ C * (C * Real.log S.N / A₀) * S.N ^ (-(7 / 10 : ℝ)) := by
  have hL := log_pos_of_three_le hN3
  refine hardpredict_scale_bounds S.hN F.p_pos F.hQ hA₀ hL hC hw ?_ hθ
  have h := F.totalWeight_upper hT hA₀ hN3 hsT hR
  exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound
    (div_nonneg hL.le hA₀.le)) F.Wscale_pos.le)).trans_eq (by unfold Wscale; ring)

end Profile
end Passages
end
end CoulombR12
