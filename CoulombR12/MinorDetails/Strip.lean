import CoulombR12.MinorDetails.Pivot

/-! On a strip of width p^(c+3κ) the pivot displacement is O(p^(c+2κ)), then the full linearization is controlled. -/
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

def width (M c₂ : ℝ) := 2*factor M c₂ + 1

lemma width_pos (mn : 0 ≤ M) (cp : 0 < c₂) : 0 < width M c₂ := by
  have := factor_pos mn cp
  unfold width
  positivity

lemma strip (mn : 0 ≤ M) (cp : 0 < c₂) (pp : 0 < p) (pu : p ≤ 1)
    (var : x ≤ factor M c₂ * p^(-0.001:ℝ) * (p+y)) (uy : y ≤ p^(0.433:ℝ)) :
    x+y ≤ width M c₂ * p^(0.432:ℝ) := by
  have u : p ≤ p^(0.433:ℝ) := by
    simpa only [Real.rpow_one] using mono pp pu (by norm_num : (0.433:ℝ) ≤ 1)
  have h := add_le_add u uy
  have d := factor_pos mn cp
  have e : x ≤ 2*factor M c₂*p^(0.432:ℝ) := by
    refine var.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
    rw [show (0.432:ℝ) = -0.001+0.433 by norm_num,Real.rpow_add pp]
    ring
  have a := uy.trans (mono pp pu (by norm_num : (0.432:ℝ) ≤ 0.433))
  unfold width
  linarith only [e,a]

def slope (M c₂ p : ℝ) := width M c₂ * p^(0.432:ℝ) + p^(0.45:ℝ)

theorem on_strip (mn : 0 ≤ M) (cp : 0 < c₂) (pp : 0 < p) (pu : p ≤ 1)
    (sm : 12*M*η ≤ c₂) (decay : p^(0.45:ℝ) ≤ η*p^(0.001:ℝ))
    (mesh : p^(0.433:ℝ) ≤ η*p^(0.001:ℝ))
    (m : Model M p F G j₀ y₀ E) (z : (r,s) ∈ E) (w : (a,t) ∈ E)
    (fn : ‖f‖ ≤ 1) (h : c₂*p^(0.001:ℝ) ≤ |f (j₀ (r,s))|)
    (ux : |t-s| ≤ η*p^(0.001:ℝ)) (uy : |a-r| ≤ p^(0.433:ℝ)) :
    |t-s| ≤ factor M c₂ * p^(-0.001:ℝ) * (p+|a-r|) ∧
    |t-s|+|a-r| ≤ width M c₂ * p^(0.432:ℝ) ∧
    ‖(t-s) • j₀ (r,s) + (a-r) • y₀ (r,s)‖ ≤
      2*M*(p + slope M c₂ p*(|t-s|+|a-r|)) := by
  have v := variation mn cp pp pu sm decay (abs_nonneg _) (abs_nonneg _) ux (uy.trans mesh)
    (pivot_error mn m pp z w fn h)
  have d := strip mn cp pp pu v uy
  exact ⟨v,d,(m.bound pp mn r s z a t w).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add d le_rfl) (by positivity))) (by positivity))⟩

end
end CoulombR12.MinorDetails
