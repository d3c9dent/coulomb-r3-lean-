import CoulombR12.InterpolationDetails.Two
import CoulombR12.InterpolationDetails.Price

/-! The minimum bound and the two costs after interpolation all apply to the same oriented mixed integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.WeakProduct
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

variable {f g : ℝ → ℝ} {E : Set ℝ}
open Passages.Mixed (kick Control)
open InterpolationDetails

theorem minimum (r : Regular u f) (t : Regular v g) (me : MeasurableSet E)
    (l : E ⊆ Icc 0 u) (m : E ⊆ Icc 0 v)
    (n : 1 ≤ N) (q : 0 < Q) (w : 0 ≤ W) (h : 1 ≤ H)
    (A₁ : Small N Q H f E) (B₁ : Diffuse N Q H W g v) :
    let J := oriented N f g E
    J^2 ≤ min (H^4*(W/Q)) (H^2*Real.sqrt (Q*W)) ∧
    J^2 ≤ H^4 * min (W/Q) (Real.sqrt (Q*W)) ∧
    (1 ≤ H*N*W*Q^4 →
      J^2 ≤ H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ∧
      H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ≤ H^(25/7:ℝ)*N^(1/7:ℝ)*W) := by
  intro J
  obtain ⟨a₁,a₂⟩ := two_bounds r t me l m n q w h A₁ B₁
  have hp := zero_lt_one.trans_le h
  have np := zero_lt_one.trans_le n
  have le : H^2 ≤ H^4 := pow_le_pow_right₀ h (by decide : 2 ≤ 4)
  refine ⟨le_min a₁ a₂,?_,?_⟩
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min a₁ (a₂.trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _)))
  · intro start₀
    have wp : 0 < W := w.lt_of_ne fun e => by norm_num [← e] at start₀
    exact price np q wp hp (sq_nonneg J) start₀ a₁ a₂

end
end CoulombR12.WeakProduct
