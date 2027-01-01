import CoulombR12.Volume.Reference
import CoulombR12.Passages.Scale

/-! Pointwise bound in the scale q, also for pins at zero relative velocity. -/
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

def growth (a T c R : ℝ) :=
  1 + R / a + (2 / T * R + (2+|Real.log c|)^2)

lemma base (nn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R) (ht : 0 < T)
    (ha : 0 < a) (hs : c/N ≤ 1) (lo : c/N ≤ r) (hi : r ≤ R) (hu : 0 ≤ u) :
    FreePin.initial a N r u + ((blockLen T N)⁻¹ * (r^2)⁻¹ + FreePin.W N r u) ≤
      growth a T c R * Real.log N ^ 2 / (r^3*FreePin.q N r u) := by
  have np : 0 < N := by linarith
  have rp := (div_pos hc np).trans_le lo
  have rp' : 0 < R := rp.trans_le hi
  let q := FreePin.q N r u
  have q₀ : c/N ≤ q := le_min hs (lo.trans
    (le_add_of_nonneg_right hu |>.trans (le_add_of_nonneg_right (by positivity))))
  have qp := (div_pos hc np).trans_le q₀
  have qt : q ≤ 1 := min_le_left ..
  have rs : r ≤ R*q := by
    unfold q FreePin.q
    rw [mul_min_of_nonneg _ _ rp'.le,mul_one]
    exact le_min hi ((show r ≤ r+u+(Real.sqrt (N*r))⁻¹ by
      linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))]).trans
      (le_mul_of_one_le_left (by positivity) hr))
  have bp : 0 < FreePin.b a N r u := lt_min ha (div_pos rp qp)
  have d : r ≤ (1+R/a)*FreePin.b a N r u*q := by
    unfold FreePin.b
    change r ≤ (1+R/a)*min a (r/q)*q
    rw [mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ qp.le]
    apply le_min
    · rw [add_mul,one_mul,div_mul_cancel₀ _ ha.ne',add_mul]
      exact rs.trans (le_add_of_nonneg_left (by positivity))
    rw [mul_assoc,div_mul_cancel₀ _ qp.ne']
    exact le_mul_of_one_le_left rp.le (by simp;positivity)
  have k := one_lt_log_of_three_le nn
  have lp : 0 < Real.log N := by linarith
  have l : 1 ≤ Real.log N ^ 2 := one_le_pow₀ k.le
  have log := Real.log_le_log (div_pos hc np) q₀
  rw [Real.log_div hc.ne' np.ne'] at log
  have logs : 1+|Real.log q| ≤ (2+|Real.log c|)*Real.log N := by
    rw [abs_of_nonpos (Real.log_nonpos qp.le qt)]
    nlinarith [neg_le_abs (Real.log c),abs_nonneg (Real.log c)]
  have hm := blockCount_pos nn
  have hm' : (blockCount N : ℝ) ≤ 2 * Real.log N ^ 2 := by
    unfold blockCount
    nlinarith [Nat.ceil_lt_add_one lp.le]
  change (FreePin.b a N r u * r^2 * q^2)⁻¹ + ((blockLen T N)⁻¹ * (r^2)⁻¹ +
    (1+|Real.log q|)^2 / (r^3*q)) ≤ _ / (r^3*q)
  rw [growth,add_mul,add_div,add_mul _ ((2+|Real.log c|)^2),add_div _ _ (r^3*q)]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · have z := d.trans (le_mul_of_one_le_right (by positivity) l)
    field_simp at z ⊢
    linarith only [z]
  · have h := mul_le_mul hm' ((mul_le_of_le_one_right rp.le qt).trans hi) (by positivity) (by positivity)
    unfold blockLen
    field_simp
    linarith only [h]
  gcongr
  rw [←mul_pow]
  gcongr

end
end CoulombR12.PinDensity
