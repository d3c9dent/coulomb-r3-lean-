import CoulombR12.SpanPrices.Ordinary

/-! The first and second terms of cycle:chb are integrated with separate majorants, including the common inverse tree factor. -/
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

/-- Combine two different integral bounds. J is the unweighted cycle estimate,
K is the constant in the q'²-weighted estimate. The logarithmic costs may be
kept in these constants. -/
theorem low_speed (n₁ : 1 ≤ N) (tn : 0 ≤ τ) (an : 0 ≤ α)
    (low : N^(-(1/3:ℝ)) ≤ q)
    (I : ℝ≥0∞) (jn : 0 ≤ H) (kn : 0 ≤ K)
    (free : I ≤ ENNReal.ofReal H)
    (paid : ENNReal.ofReal ((q+price N M τ)^2) * I ≤ ENNReal.ofReal (K*Real.sqrt Q)) :
    ENNReal.ofReal (N^(-M+δ) *
      (N^(-1+4*α)*((q+price N M τ)/q) + (price N M τ*(q+price N M τ))^2)) * I ≤
    ENNReal.ofReal (common N δ α τ *
      ((N^(-M)+N^(-(1/6:ℝ)-M/2))*H + K*Real.sqrt Q)) := by
  have np := zero_lt_one.trans_le n₁
  have qp := (Real.rpow_pos_of_pos np _).trans_le low
  have pp := positive np M τ
  rw [mul_add,mul_pow,←mul_assoc (N^(-M+δ)) (price N M τ ^ 2),ENNReal.ofReal_add
    (by positivity) (by positivity),add_mul,mul_add (common N δ α τ),
    ←mul_assoc (common N δ α τ) _ H,ENNReal.ofReal_add
    (by unfold common;positivity) (by unfold common;positivity)]
  refine add_le_add ?_ ?_
  · rw [ENNReal.ofReal_mul (by unfold common;positivity :
        0 ≤ common N δ α τ*(N^(-M)+N^(-(1/6:ℝ)-M/2)))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (direct n₁ tn low)) free
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ N^(-M+δ)*price N M τ^2),mul_assoc,
      ENNReal.ofReal_mul (by unfold common;positivity : 0 ≤ common N δ α τ)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (persistent n₁ an)) paid

end
end CoulombR12.SpanPrices
