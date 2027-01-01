import CoulombR12.SharpMinor.Bound

/-! The first-coordinate estimate on a square of side η p^κ, retaining the printed value κ = 1/1000. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MinorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist card_grid)
open SharpMinor (Model)
variable {T R M p c₁ c₂ η U A D W ε x y r s a t b k : ℝ}
  {F G j₀ y₀ : ℝ × ℝ → R3} {f g : R3 →L[ℝ] ℝ} {E : Set (ℝ × ℝ)} {j v : R3}
set_option synthInstance.maxSize 8192

def factor (M c₂ : ℝ) := (6*M + c₂) / c₂

lemma factor_pos (mn : 0 ≤ M) (cp : 0 < c₂) : 0 < factor M c₂ := by
  unfold factor; positivity

lemma variation (mn : 0 ≤ M) (cp : 0 < c₂) (pp : 0 < p) (pu : p ≤ 1)
    (sm : 12*M*η ≤ c₂) (decay : p^(0.45:ℝ) ≤ η*p^(0.001:ℝ))
    (xn : 0 ≤ x) (yn : 0 ≤ y) (ux : x ≤ η*p^(0.001:ℝ)) (uy : y ≤ η*p^(0.001:ℝ))
    (pivot : c₂*p^(0.001:ℝ)*x ≤ remainder (2*M) p x y + M*y) :
    x ≤ factor M c₂ * p^(-0.001:ℝ) * (p+y) := by
  have e : 4*M*(x+y+p^(0.45:ℝ)) ≤ c₂*p^(0.001:ℝ) := by
    have d : x+y+p^(0.45:ℝ) ≤ 3*(η*p^(0.001:ℝ)) := by linarith only [ux,uy,decay]
    linarith only [mul_le_mul_of_nonneg_left d mn,
      mul_le_mul_of_nonneg_right sm (Real.rpow_nonneg pp.le (0.001:ℝ))]
  have h := mul_le_mul_of_nonneg_right e (add_nonneg xn yn)
  have i := mul_le_mul_of_nonneg_left (Real.rpow_le_one pp.le pu
    (by norm_num : (0:ℝ) ≤ 0.001)) (mul_nonneg cp.le yn)
  unfold remainder at pivot
  rw [factor,Real.rpow_neg pp.le,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ cp]
  linarith only [pivot,h,i,mul_nonneg cp.le pp.le,mul_nonneg mn pp.le,mul_nonneg mn yn]

lemma pivot_error (mn : 0 ≤ M) (m : Model M p F G j₀ y₀ E)
    (pp : 0 < p) (z : (r,s) ∈ E) (w : (a,t) ∈ E)
    (fn : ‖f‖ ≤ 1) (h : c₂*p^(0.001:ℝ) ≤ |f (j₀ (r,s))|) :
    c₂*p^(0.001:ℝ)*|t-s| ≤ remainder (2*M) p |t-s| |a-r| + M*|a-r| := by
  let j := j₀ (r,s)
  let v := y₀ (r,s)
  have e : ‖f ((t-s) • j + (a-r) • v)‖ ≤ remainder (2*M) p |t-s| |a-r| :=
    ((f.le_of_opNorm_le fn _).trans_eq (one_mul _)).trans (m.bound pp mn r s z a t w)
  have d : ‖f v‖ ≤ M := ((f.le_of_opNorm_le fn _).trans_eq (one_mul _)).trans (m.size _ _ z).2
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs] at e
  have b := abs_sub ((t-s) * f j + (a-r) * f v) ((a-r)*f v)
  rw [add_sub_cancel_right,abs_mul,abs_mul (a-r)] at b
  rw [Real.norm_eq_abs] at d
  rw [mul_comm _ |t-s|,mul_comm M]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    (b.trans (add_le_add e (mul_le_mul_of_nonneg_left d (abs_nonneg _))))

end
end CoulombR12.MinorDetails
