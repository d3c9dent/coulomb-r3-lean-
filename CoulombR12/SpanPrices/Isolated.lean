import CoulombR12.SpanPrices.Scale

/-! The near-star quotient and full normalized chord product, keeping the logarithmic factor in the deflection estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SpanPrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open UnmarkedTable (fixedP)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud)
variable {N M C K Q p q x y b μ δ α τ ι ψ L w H A S D E κ : ℝ}

lemma fraction (np : 0 < N) :
    price N M τ ^ 3 / (Q * floor N μ ^ 2) =
      price N M τ / Q * N^(M+2*τ+2*μ) := by
  have s : price N M τ ^ 2 = floor N μ ^ 2 * N^(M+2*τ+2*μ) := by
    unfold price floor Marks.raw
    simp only [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
    congr 1
    push_cast
    ring
  have l := base np μ
  rw [pow_succ,s,div_mul_eq_mul_div,div_mul_eq_div_div,div_right_comm]
  rw [show floor N μ ^ 2 * N^(M+2*τ+2*μ) * price N M τ =
    price N M τ * N^(M+2*τ+2*μ) * floor N μ ^ 2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 l.ne')]

theorem nearstar (np : 0 < N)
    (deflect : N^(-(1/2:ℝ))*N^(M/2)/Q ≤ C*N^(-2*ι)) :
    price N M τ ^ 3 / (Q * floor N μ ^ 2) ≤ C*N^(M-2*ι+3*τ+2*μ) := by
  rw [fraction np]
  refine (mul_le_mul_of_nonneg_right (small (τ:=τ) np deflect)
    (by positivity : 0 ≤ N^(M+2*τ+2*μ))).trans_eq ?_
  rw [mul_assoc,←Real.rpow_add np]
  congr 2
  ring

theorem isocost (n₁ : 1 ≤ N) (mn : 0 ≤ μ) (tn : 0 ≤ τ)
    (deflect : N^(-(1/2:ℝ))*N^(M/2)/Q ≤ C*N^(-2*ι))
    (cut : floor N μ ≤ p) (wt : N^M ≤ w) (qp : 0 < Q) :
    chord N α p (Marks.raw N (3*μ)) * (N^δ / w) *
        (1 + price N M τ ^ 3 / (Q * floor N μ ^ 2)) ≤
      N^(-1+δ+4*α+14*μ+3*τ) * (N^(-M)+C*N^(-2*ι)) := by
  have np := zero_lt_one.trans_le n₁
  have wp := (Real.rpow_pos_of_pos np M).trans_le wt
  have pp := positive np M τ
  have fp := base np μ
  obtain ⟨x,y⟩ := chordone (α:=α) (δ:=δ) n₁ cut mn wt
  refine (mul_le_mul (mul_le_mul x y (by positivity) (by positivity))
    (add_le_add_right (nearstar (μ:=μ) (τ:=τ) np deflect) 1) (by positivity)
    (by positivity)).trans ?_
  rw [mul_add,mul_one,mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith)
  · rw [mul_left_comm _ C,mul_left_comm (N^(-1+δ+4*α+14*μ+3*τ)) C]
    simp only [←Real.rpow_add np]
    congr 2
    ring

end
end CoulombR12.SpanPrices
