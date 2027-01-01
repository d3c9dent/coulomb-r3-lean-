import CoulombR12.TwoIntegral.Tier

/-! Substitute both normalized chord costs and the integral estimates. In the heavy case retain the actual two-valued direct-arm loss until the last step. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open TwoIntegral (DM)
variable {a' : ℝ}

/-- Small-span substitution with all powers still visible. -/
theorem low (np : 0 < N) :
    N^(-2+24*μ₀+8*α+δ) * N^((1/2:ℝ)+5*μ₀) * N^((1/3:ℝ)+μ₀+2*a') =
      N^(-1+8*α+δ-1/6+30*μ₀+2*a') := by
  simp only [← Real.rpow_add np]
  congr 1
  ring

theorem high (np : 0 < (n:ℝ)) (qp : 0 < Q) :
    (n:ℝ)^(-2+24*μ₁+8*α+δ) * ((n:ℝ)^(-M)*Q^2) *
        (DM n M / ((n:ℝ)^(-(1/2:ℝ)-5*μ₁)*Q)^2) =
      (n:ℝ)^(-1+8*α+δ+34*μ₁-M) * DM n M := by
  rw [mul_pow,← Real.rpow_mul_natCast np.le]
  have eq : (n:ℝ)^(-2+24*μ₁+8*α+δ) * (n:ℝ)^(-M) /
      (n:ℝ)^((-(1/2:ℝ)-5*μ₁)*(↑(2:ℕ):ℝ)) = (n:ℝ)^(-1+8*α+δ+34*μ₁-M) := by
    rw [← Real.rpow_add np,← Real.rpow_sub np]
    congr 1
    push_cast
    ring
  rw [← eq]
  field_simp

theorem discount (n₁ : 1 ≤ (n:ℝ)) (m : μ₀/2 ≤ M) :
    (n:ℝ)^(-M) * DM n M ≤ (n:ℝ)^(-μ₀/2) := by
  unfold DM
  split
  · rw [mul_one]
    exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith)
  · rename_i b
    rw [← Real.rpow_add (zero_lt_one.trans_le n₁)]
    have d : μ₀/2 < 1/6-ι₀ := by norm_num [μ₀,ι₀,Tree.d₀,Fan.η]
    exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith)

theorem heavy_paid (n₁ : 1 ≤ (n:ℝ)) (m : μ₀/2 ≤ M) (qp : 0 < Q) :
    (n:ℝ)^(-2+24*μ₁+8*α+δ) * ((n:ℝ)^(-M)*Q^2) *
        (DM n M / ((n:ℝ)^(-(1/2:ℝ)-5*μ₁)*Q)^2) ≤
      (n:ℝ)^(-1+8*α+δ+34*μ₁-μ₀/2) := by
  have np := zero_lt_one.trans_le n₁
  rw [high np qp,sub_eq_add_neg _ M,sub_eq_add_neg _ (μ₀/2),Real.rpow_add np,
    Real.rpow_add np _ (-(μ₀/2)),mul_assoc,← neg_div]
  exact mul_le_mul_of_nonneg_left (discount n₁ m) (by positivity)

end
end CoulombR12.SpanDetails
