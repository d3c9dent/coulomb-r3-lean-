import CoulombR12.InitialDetails.Bound

/-! The conditional heavy-edge tail, preserving the factor N^(3c) and the printed exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

def heavyPart (N y : ℝ) := if Real.log N * N^(99/100:ℝ) ≤ y then y else 0

lemma heavy_power (hn : 3 ≤ N) (hp : 1 < p) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    N^(3*c) * heavyPart N y ≤ N^(3*c-99/100*(p-1)) * y^p := by
  have np : 0 < N := by linarith
  unfold heavyPart
  split
  next a =>
    have q := (le_mul_of_one_le_left (by positivity : 0 ≤ N^(99/100:ℝ))
      (one_lt_log_of_three_le hn).le).trans a
    have y0 := (Real.rpow_pos_of_pos np _).trans_le q
    have z := Real.rpow_le_rpow (by positivity) q (sub_nonneg.mpr hp.le)
    have k : N^(99/100*(p-1)) ≤ y^(p-1) := by rwa [Real.rpow_mul np.le]
    rw [Real.rpow_sub np, div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left k hy).trans (le_of_eq ?_)
    rw [mul_comm,Real.rpow_sub_one y0.ne',div_mul_cancel₀ _ y0.ne']
  rw [mul_zero]
  positivity

lemma vanished (h : b ≤ 1/10) (hc : C ≤ 1/10) :
    3*C-99/100*(order b-1) < 0 := by
  unfold order
  linarith

theorem expectation (F : ExtendedBackground) (hn : 3 ≤ N) (ha : 0 < A)
    (hp : 1 < p) (ht : 2*p < 3) (c : ℝ) (x : Pt) :
    ENNReal.ofReal (N^(3*c)) *
      (∫⁻ y, ENNReal.ofReal (heavyPart N (energy F N A (x-y))) ∂law F) ≤
      ENNReal.ofReal (N^(3*c-99/100*(p-1)) * fee F A p) := by
  have np : 0 < N := by linarith
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (row F N ha (zero_lt_one.trans hp) ht x) _)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only [moment]
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (heavy_power hn hp (energy_nn F N ha (x-y)) c)

end
end CoulombR12.InitialDetails
