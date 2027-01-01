import CoulombR12.MinorDetails.Strip

/-! The two cofactor identities bound both displacements. Absorption uses λ₀ > c+κ and c+2κ > c+κ. -/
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

lemma test (fn : ‖f‖ ≤ 1) (j : R3) : |f j| ≤ ‖j‖ := by
  rw [←Real.norm_eq_abs]
  exact (f.le_of_opNorm_le fn j).trans_eq (one_mul _)

lemma cofactor (jn : ‖j‖ ≤ M) (vn : ‖v‖ ≤ M) (fn : ‖f‖ ≤ 1) (gn : ‖g‖ ≤ 1)
    (h : D ≤ |f j * g v - f v * g j|) (x y : ℝ) :
    D*(|x|+|y|) ≤ 4*M*‖x • j + y • v‖ := by
  let d := x • j + y • v
  have mn := (norm_nonneg _).trans jn
  have b (u) (hu : ‖u‖ ≤ M) :
      |f d * g u - f u * g d| ≤ 2*M*‖d‖ := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (test fn _) ((test gn _).trans hu) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul ((test fn _).trans hu) (test gn _) (abs_nonneg _) mn)).trans_eq (by ring)
  have a : D*|x| ≤ 2*M*‖d‖ := by
    have e : (f j*g v - f v*g j)*x = f d*g v - f v*g d := by
      simp only [d,map_add,map_smul,smul_eq_mul]
      ring
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg x)).trans (by rw [←abs_mul,e];exact b v vn)
  have c : D*|y| ≤ 2*M*‖d‖ := by
    have e : (f j*g v - f v*g j)*y = -(f d*g j - f j*g d) := by
      simp only [d,map_add,map_smul,smul_eq_mul]
      ring
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg y)).trans (by rw [←abs_mul,e,abs_neg];exact b j jn)
  rw [mul_add]
  exact (add_le_add a c).trans_eq (by unfold d;ring)

lemma absorb (mn : 0 ≤ M) (dp : 0 < D) (yn : 0 ≤ y)
    (en : 0 ≤ ε) (sm : 16*M^2*ε ≤ D) (cof : D*x ≤ 4*M*y)
    (bound : y ≤ 2*M*(p+ε*x)) : y ≤ 4*M*p := by
  have i : D*(4*M*ε*x) ≤ D*y := by
    have a := mul_le_mul_of_nonneg_right cof (show 0 ≤ 4*M*ε by positivity)
    linarith only [a,mul_le_mul_of_nonneg_right sm yn]
  linarith only [bound,le_of_mul_le_mul_left i dp]

end
end CoulombR12.MinorDetails
