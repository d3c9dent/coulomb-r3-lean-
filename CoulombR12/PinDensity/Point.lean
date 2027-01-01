import CoulombR12.PinDensity.Base

/-! The full pin density, including the initial band and the time shear. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}

lemma growth_pos (ha : 0 < a) (ht : 0 < T) (hR : 1 ≤ R) (c : ℝ) :
    0 < growth a T c R := by unfold growth; positivity [zero_lt_one.trans_le hR]

lemma point (nn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R) (ht : 0 < T)
    (ha : 0 < a) (hs : c/N ≤ 1) (hp : 0 < p) (qp : 0 < Q) (cp : 0 < C)
    (lo : p/2 ≤ ‖(pre x).2.1‖) (sq : Q/C ≤ scale N (pre x).2) :
    free N c R a T A x ≤ TreeVolume.factor N A *
      ENNReal.ofReal (8*C*growth a T c R * Real.log N ^ 2 / (p^3*Q)) := by
  unfold free
  split
  next e =>
    let z := (pre x).2
    have zp : 0 < ‖z.1‖ := (half_pos hp).trans_le lo
    have sp : 0 < scale N z := (div_pos qp cp).trans_le sq
    have b := base nn hc hr ht ha hs e.1 e.2.1 (norm_nonneg z.2)
    have np : 0 < N := by linarith
    have start_nn : 0 ≤ start N a z := by
      change 0 ≤ (min a (‖z.1‖ / scale N z) * ‖z.1‖ ^ 2 * scale N z ^ 2)⁻¹
      positivity
    have out_nn : 0 ≤ out N (blockLen T N) z := by
      change 0 ≤ (blockLen T N)⁻¹ * (‖z.1‖^2)⁻¹ +
        (1+|Real.log (scale N z)|)^2 / (‖z.1‖^3*scale N z)
      unfold blockLen
      positivity
    unfold rate
    apply mul_le_mul_right
    apply le_trans (b:=ENNReal.ofReal (start N a z) + ENNReal.ofReal (out N (blockLen T N) z))
    · apply add_le_add <;> split <;> first | exact le_rfl | exact bot_le
    rw [←ENNReal.ofReal_add start_nn out_nn]
    apply ENNReal.ofReal_le_ofReal
    refine b.trans ?_
    calc
      _ ≤ growth a T c R * Real.log N ^ 2 / ((p/2)^3*(Q/C)) := by
        have := growth_pos ha ht hr c
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ (by positivity) lo 3) sq (by positivity) (by positivity))
      _ = _ := by field_simp;norm_num
  exact bot_le

end
end CoulombR12.PinDensity
