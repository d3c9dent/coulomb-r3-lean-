import CoulombR12.Ranks.Threshold

/-! Exponent identities and inequalities retaining the full fifth-root gain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ranks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3
open FirstEquality (power power_nn power_le power_plus power_times power_zero power_one)
open Initial (ud)
open CoulombR12.Tree (d₀ reserve)
variable {n k b r m g j l M₀ : ℕ} {a σ x y : ℝ}


variable {C D Z L R K K₁ Q : ℝ≥0∞} (np : 1 ≤ (n:ℝ))
    (one : 1 ≤ C) (low : D ≤ C ^ k)

lemma power_rpow (n : ℕ) (x : ℝ) {t : ℝ} (p : 0 ≤ t) :
    power n x ^ t = power n (x*t) := by
  unfold power
  rw [Real.rpow_mul (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) p]

include np low in
lemma holder (high : Z ≤ C ^ k * power n x) (h : x*(1/5) ≤ y) :
    D ^ (4/5:ℝ) * Z ^ (1/5:ℝ) ≤ C ^ k * power n y := by
  refine (mul_le_mul' (ENNReal.rpow_le_rpow low (by norm_num : (0:ℝ) ≤ 4/5))
    (ENNReal.rpow_le_rpow high (by norm_num : (0:ℝ) ≤ 1/5))).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←mul_assoc,
    ← ENNReal.rpow_add_of_nonneg (4/5) (1/5) (by norm_num) (by norm_num),
    power_rpow _ _ (by norm_num),show (4/5:ℝ)+1/5=1 by norm_num,ENNReal.rpow_one]
  exact mul_le_mul_right (power_le np h) _

include np low in
lemma marked (h : g = 0 ∨ (g < limit r M₀ ∧ 0 < l) ∨ minimum ≤ l) :
    D * Measured.saving n ^ l ≤ C^k * power n (-saved r M₀ g) := by
  have u := power_le np (free h)
  rw [power_times] at u
  exact mul_le_mul' low u

include np low in
lemma few (e : Enough r) (t : l < minimum)
    (high : Q ≤ C^k) :
    D ^ (4/5:ℝ) * (Anchors.price n ^ l * (Q * power n (-reserve*r))) ^ (1/5:ℝ) ≤
      C^k * power n (-40) := by
  apply holder np low _ (faint e t)
  rw [power_plus (zero_lt_one.trans_le np),power_times n 1.35 l]
  rw [mul_left_comm]
  exact mul_le_mul_left high _

include np low in
lemma low_rank (high : Q ≤ C^k) :
    D ^ (4/5:ℝ) * (Q * power n (-reserve*1)) ^ (1/5:ℝ) ≤ C^k * power n (-d₀) := by
  apply holder np low (mul_le_mul_left high _)
  unfold reserve
  linarith

include np in
lemma price_one (l : ℕ) : Measured.saving n ^ l ≤ 1 := by
  have e := power_le np (show -ud * (l:ℝ) ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Initial.ud_pos.le) (Nat.cast_nonneg _))
  rw [power_times,power_zero] at e
  exact e

end
end CoulombR12.Ranks
