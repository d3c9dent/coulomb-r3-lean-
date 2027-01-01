import CoulombR12.Hard.Pin

/-! The additional true tail is paid at its own scale, on each side
of the pin. Compare Section2.HardPredictScales. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages



private theorem eventually_const_mul_rpow_le {a b : ℝ} (hab : a < b) (D : ℝ) :
    ∀ᶠ N : ℝ in atTop, D * N ^ a ≤ N ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop D,
    eventually_gt_atTop (0 : ℝ)] with N hD hN
  calc
    _ ≤ N ^ (b - a) * N ^ a := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring

theorem core_budget {Cpin cpin c D Mmax Ctail Dtail : ℝ}
    (hCpin : 0 ≤ Cpin) (hcpin : 0 < cpin) (hc : 0 < c)
    (hD : 0 ≤ D) (hMmax : 0 ≤ Mmax) (hCtail : 0 ≤ Ctail) (_hDt : 0 ≤ Dtail) :
    ∀ᶠ N : ℝ in atTop, ∀ {p Q M : ℝ},
      0 < p → 0 < Q → Q ≤ 1 → 0 ≤ M → M ≤ Mmax →
      p ≤ N ^ (-(2 / 3 : ℝ)) → Q⁻¹ ≤ N ^ (1 / 6 : ℝ) →
      let H := N ^ (-(1 / 4 : ℝ))
      let E := 2 * N ^ (-(3 / 10 : ℝ)) + D * (p + Q * H) * H
      Cpin * p ≤ cpin * H * Q ∧ (1 + M * Real.exp M) * E < c * Q / 2 ∧
      M * Real.exp M * E + 2 * (Dtail * N ^ (-(3 / 10 : ℝ)) + Ctail / (N * Q ^ 2 * H)) ≤ N ^ (-(1 / 8 : ℝ)) := by
  let M₀ := Mmax * Real.exp Mmax
  let D₀ := 2 + 2 * D
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hpinC := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).eventually_ge_atTop (Cpin / cpin)
  have hcoreC := (tendsto_rpow_atTop (show 0 < (2 / 15 : ℝ) by norm_num)).eventually_gt_atTop
    ((1 + M₀) * D₀ / (c / 2))
  have htotal := eventually_const_mul_rpow_le
    (show -(3 / 10 : ℝ) < -(1 / 8 : ℝ) by norm_num) (M₀ * D₀ + 2 * (Dtail + Ctail))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpinC, hcoreC, htotal] with N hN hpC hcC htC
  have hN' : 0 < N := zero_lt_one.trans_le hN
  intro p Q M hp hQ hQ1 hM hM₁ hpN hQN
  dsimp only
  let H := N ^ (-(1 / 4 : ℝ))
  let E := 2 * N ^ (-(3 / 10 : ℝ)) + D * (p + Q * H) * H
  have hH := Real.rpow_pos_of_pos hN' (-(1 / 4 : ℝ))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hME : M * Real.exp M ≤ M₀ :=
    mul_le_mul hM₁ (Real.exp_le_exp.2 hM₁) (Real.exp_pos _).le hMmax
  have hpQ : p / Q ≤ N ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hpN hQN (inv_nonneg.mpr hQ.le) (Real.rpow_nonneg hN'.le _)).trans_eq
      (by rw [← Real.rpow_add hN']; congr 1; norm_num)
  have hPin : Cpin * (p / Q) ≤ cpin * H := by
    refine (mul_le_mul_of_nonneg_left hpQ hCpin).trans ?_
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hcpin).1 hpC) (Real.rpow_nonneg hN'.le (-(1 / 2 : ℝ)))
    refine h.trans_eq ?_
    dsimp [H]
    rw [mul_comm (N ^ (1 / 4 : ℝ)) cpin, mul_assoc, ← Real.rpow_add hN']
    congr 2
    norm_num
  have hE' : E ≤ D₀ * N ^ (-(3 / 10 : ℝ)) := by
    have h₁ : p * H ≤ N ^ (-(3 / 10 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hpN hH.le).trans ?_
      rw [← Real.rpow_add hN']
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have h₂ : Q * H * H ≤ N ^ (-(3 / 10 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hH.le hQ1) hH.le).trans ?_
      rw [← Real.rpow_add hN']
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    dsimp [E, D₀]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hD, mul_le_mul_of_nonneg_left h₂ hD]
  refine ⟨?_, ?_, ?_⟩
  · exact (div_le_iff₀ hQ).1 (show Cpin * p / Q ≤ cpin * H by
      rw [mul_div_assoc]
      exact hPin)
  · have hcore : (1 + M * Real.exp M) * E / Q < c / 2 := by
      rw [div_eq_mul_inv]
      have h : ((1 + M₀) * D₀) * N ^ (-(2 / 15 : ℝ)) < c / 2 := by
        have hh : (1 + M₀) * D₀ < N ^ (2 / 15 : ℝ) * (c / 2) :=
          (div_lt_iff₀ (half_pos hc)).1 hcC
        have hp' := Real.rpow_pos_of_pos hN' (2 / 15 : ℝ)
        rw [Real.rpow_neg hN'.le, ← div_eq_mul_inv]
        exact (div_lt_iff₀ hp').2 (by linarith only [hh])
      exact (calc
        _ ≤ ((1 + M₀) * (D₀ * N ^ (-(3 / 10 : ℝ)))) * N ^ (1 / 6 : ℝ) :=
          mul_le_mul (mul_le_mul (add_le_add_right hME _) hE' hE
            (by positivity)) hQN (inv_nonneg.mpr hQ.le) (by positivity)
        _ = ((1 + M₀) * D₀) * N ^ (-(2 / 15 : ℝ)) := by
          rw [show ((1 + M₀) * (D₀ * N ^ (-(3 / 10 : ℝ)))) * N ^ (1 / 6 : ℝ) =
            ((1 + M₀) * D₀) * (N ^ (-(3 / 10 : ℝ)) * N ^ (1 / 6 : ℝ)) by ring,
            ← Real.rpow_add hN']; congr 2; norm_num
        _ < _ := h)
    exact ((div_lt_iff₀ hQ).1 hcore).trans_eq (by ring)
  · have hTail : (N * Q ^ 2 * H)⁻¹ ≤ N ^ (-(3 / 10 : ℝ)) := by
      have hQ₂ := pow_le_pow_left₀ (inv_nonneg.mpr hQ.le) hQN 2
      have hrpow : ((N ^ (1 / 6 : ℝ)) ^ (2 : ℕ)) = N ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]; congr 1; norm_num
      rw [hrpow, inv_pow] at hQ₂
      calc
        _ = (N⁻¹ * H⁻¹) * (Q ^ 2)⁻¹ := by simp only [mul_inv]; ring
        _ ≤ (N⁻¹ * H⁻¹) * N ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ₂ (by positivity)
        _ = N ^ (-(5 / 12 : ℝ)) := by
          dsimp only [H]
          rw [← Real.rpow_neg_one, Real.rpow_neg hN'.le (1 / 4 : ℝ), inv_inv,
            ← Real.rpow_add hN', ← Real.rpow_add hN']; congr 1; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hTail' : Ctail / (N * Q ^ 2 * H) ≤ Ctail * N ^ (-(3 / 10 : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hTail hCtail
    exact (add_le_add (mul_le_mul hME hE' hE hM₀)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hTail') (by norm_num : (0:ℝ) ≤ 2))).trans
      ((le_of_eq (by ring)).trans htC)

end Passages
end
end CoulombR12
