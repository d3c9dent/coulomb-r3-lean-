import CoulombR12.CycleMix.Weak

/-! The two isolated histories share one initial scale. Their two conversions cancel it exactly. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

variable {f g : ℝ → ℝ} {E : Set ℝ}
open Passages.Mixed (kick Control)
variable (np : 0 < N) (r : Regular u f) (t : Regular v g)
    (me : MeasurableSet E) (l : E ⊆ Icc 0 u) (m : E ⊆ Icc 0 v)

lemma scale_cancel (q : 0 < Q) (wp : 0 ≤ W) (vp : 0 ≤ V) (hp : 0 ≤ H)
    (a : 0 ≤ A) (b : 0 ≤ K) (z : 1 ≤ Z)
    (upper : W ≤ H*(U/Q)) (lower : K ≤ H*Q*V) (pay : U*A ≤ Z) :
    (W/Z)*Real.sqrt (A*K) ≤ H*Real.sqrt (W*V) := by
  have zp := zero_lt_one.trans_le z
  have h : W*A*K ≤ Z^2*H^2*V := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right upper a) lower b
      (mul_nonneg (wp.trans upper) a)).trans ?_
    rw [show H*(U/Q)*A*(H*Q*V) = U*A*H^2*V by field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pay.trans (by nlinarith : Z ≤ Z^2)) (sq_nonneg _)) vp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = W*(W*A*K) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h wp).trans_eq (by ring)

include np r t me l m
theorem two (q : 0 < Q) (x : Control N Q H A f E) (y : Control N Q H K g E) :
    (∫ u in E, k N f g u) ≤ 4*H*Real.sqrt (A*K) := by
  have a := (first np r t me l m y.sup).trans
    ((mul_le_mul_of_nonneg_left x.square (Real.sqrt_nonneg _)).trans_eq
      (Mixed.radial_product np q x.nonneg))
  have b := (first np t r me m l x.sup).trans
    ((mul_le_mul_of_nonneg_left y.square (Real.sqrt_nonneg _)).trans_eq
      (Mixed.radial_product np q y.nonneg))
  rw [mul_comm K A] at b
  rw [split np r t me l m]
  exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)


end
end CoulombR12.CycleMix
