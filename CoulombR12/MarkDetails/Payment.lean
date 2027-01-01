import CoulombR12.MarkDetails.Scales

/-! Exact maximum in the cost for the marked test M, including a dyadic endpoint, and the neighbor cost in test C. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

theorem price (nn : 1 ≤ N) (qp : 0 < Q) (qu : Q ≤ 1)
    (lower : N^a ≤ 2*h) :
    Q/h * (hit N Q C v + outside N b τ)^2 * N^(-b) ≤
      4*(C^2+1)*N^(budget a b v τ) := by
  have np := zero_lt_one.trans_le nn
  have hp : 0 < h := by linarith [Real.rpow_pos_of_pos np a]
  let x := max (3*v/2) (b+4*τ)
  have r : Q * (hit N Q C v + outside N b τ)^2 ≤ 2*(C^2+1)*N^(-1+x:ℝ) := by
    have l : Q * hit N Q C v^2 ≤ C^2*N^(-1+x:ℝ) := by
      rw [(scales (C:=C) (v:=v) (b:=b) (τ:=τ) np qp).1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn
        (add_le_add_right (le_max_left ..) _)) (sq_nonneg _)
    have u : Q * outside N b τ ^ 2 ≤ N^(-1+x:ℝ) := by
      refine (mul_le_of_le_one_left (sq_nonneg _) qu).trans ?_
      rw [(scales (C:=C) (v:=v) (b:=b) (τ:=τ) np qp).2]
      exact Real.rpow_le_rpow_of_exponent_le nn (add_le_add_right (le_max_right ..) _)
    nlinarith only [l,u,mul_nonneg qp.le (sq_nonneg (hit N Q C v-outside N b τ))]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
  calc
    _ ≤ 2*(C^2+1)*N^(-1+x:ℝ)*N^(-b) := mul_le_mul_of_nonneg_right r (by positivity)
    _ = 2*(C^2+1)*N^(budget a b v τ)*N^a := by
      rw [mul_assoc (2*_ : ℝ),←Real.rpow_add np,mul_assoc (2*_ : ℝ),←Real.rpow_add np]
      unfold budget x
      congr 2
      ring
    _ ≤ 2*(C^2+1)*N^(budget a b v τ)*(2*h) :=
      mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := by ring

theorem gain (high : 2*v-δ ≤ a) (bn : 0 ≤ b) :
    budget a b v τ ≤ -1-min (v/2) (2*v-4*τ)+δ := by
  unfold budget
  rcases le_total (3*v/2) (b+4*τ) with l|l
  · rw [max_eq_right l]
    linarith [min_le_right (v/2) (2*v-4*τ)]
  rw [max_eq_left l]
  linarith [min_le_left (v/2) (2*v-4*τ)]

theorem crude (np : 0 < N) (qp : 0 < Q) (lower : N^a ≤ 2*h) :
    Q/h * (C*radius N Q*N^(β/2+2*τ))^2 * N^(-b) ≤
      2*C^2*N^(-1+β+4*τ-a-b:ℝ) := by
  have hp : 0 < h := by linarith [Real.rpow_pos_of_pos np a]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
  apply le_trans _ (le_of_eq (by ring :
    C^2*N^(-1+β+4*τ-a-b:ℝ)*(2*h)=2*C^2*N^(-1+β+4*τ-a-b:ℝ)*h))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower (by positivity))
  rw [mul_pow,mul_pow,radius_sq np qp,←Real.rpow_mul_natCast np.le,
    mul_assoc (C^2) _ (N^a),←Real.rpow_add np,show -1+β+4*τ-a-b+a = -1+(β/2+2*τ)*(↑(2:ℕ):ℝ)+ -b by push_cast;ring,
    Real.rpow_add np,Real.rpow_add np,Real.rpow_neg np.le (1:ℝ),Real.rpow_one]
  field_simp

end
end CoulombR12.MarkDetails
