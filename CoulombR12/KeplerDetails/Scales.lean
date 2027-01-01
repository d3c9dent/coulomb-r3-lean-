import CoulombR12.KeplerDetails.Motion

/-! Power savings in p/(HQ) and the velocity error divided by Q, and the explicit core and tail costs at H=N⁻¹ᐟ⁴. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {K : KeplerSolution} {N C Q H T a b t u p c m L : ℝ}
set_option synthInstance.maxSize 8192

def horizon (N : ℝ) := N^(-(1/4:ℝ))
def error (N : ℝ) := N^(-(3/10:ℝ))

theorem estimates (hn : 1 ≤ N) (qp : 0 < Q) (q1 : Q ≤ 1)
    (pr : p ≤ N^(-(2/3:ℝ))) (qi : Q⁻¹ ≤ N^(1/6:ℝ)) :
    p ≤ N^(-(1/4:ℝ)) * (horizon N * Q) ∧
    error N ≤ N^(-(2/15:ℝ)) * Q ∧
    (p+Q*horizon N)*horizon N ≤ 2*error N ∧
    1/(N*Q^2*horizon N) ≤ horizon N := by
  have np := zero_lt_one.trans_le hn
  have hp : 0 < horizon N := by unfold horizon; positivity
  have hp2 : horizon N * horizon N = N^(-(1/2:ℝ)) := by
    unfold horizon
    rw [←Real.rpow_add np]; norm_num
  have r : p * Q⁻¹ ≤ horizon N * horizon N := by
    rw [hp2]
    refine (mul_le_mul pr qi (by positivity) (by positivity)).trans_eq ?_
    rw [←Real.rpow_add np]; norm_num
  have s : error N * Q⁻¹ ≤ N^(-(2/15:ℝ)) := by
    unfold error
    refine (mul_le_mul_of_nonneg_left qi (by positivity : 0 ≤ N^(-(3/10:ℝ)))).trans_eq ?_
    rw [←Real.rpow_add np]; norm_num
  have u : p ≤ horizon N := pr.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : -(2/3:ℝ) ≤ -(1/4:ℝ)))
  have v := (mul_le_of_le_one_left hp.le q1)
  have g : horizon N * horizon N ≤ error N := by
    rw [hp2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [←div_eq_mul_inv,div_le_iff₀ qp,mul_assoc] at r
  rw [←div_eq_mul_inv,div_le_iff₀ qp] at s
  refine ⟨r,s,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right (add_le_add u v) hp.le]
  · have a := pow_le_pow_left₀ (inv_pos.mpr qp).le qi 2
    have b : Q⁻¹ ^ 2 ≤ N * (horizon N * horizon N) := by
      refine a.trans ?_
      rw [hp2,←Real.rpow_natCast,←Real.rpow_mul np.le]
      nth_rw 2 [←Real.rpow_one N]
      rw [←Real.rpow_add np]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    field_simp at b ⊢
    linarith

theorem core (hn : 1 ≤ N) (qp : 0 < Q) (q1 : Q ≤ 1)
    (pr : p ≤ N^(-(2/3:ℝ))) (qi : Q⁻¹ ≤ N^(1/6:ℝ)) (cn : 0 ≤ C) :
    2*error N+C*(p+Q*horizon N)*horizon N ≤ (2+2*C)*error N :=
  by linarith [mul_le_mul_of_nonneg_left (estimates hn qp q1 pr qi).2.2.1 cn]

end
end CoulombR12.KeplerDetails
