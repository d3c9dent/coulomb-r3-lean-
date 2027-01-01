import CoulombR12.ExactScales.Pin

/-! The potential term is uniformly negligible compared with every admitted speed scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

lemma potential (n : 0 < N) (l : N^(-1/2-μ) ≤ r) :
    (Real.sqrt (N*r))⁻¹ ≤ N^(-1/4+μ/2) := by
  have e : 0 < N^(-1/2-μ) := by positivity
  rw [Real.sqrt_eq_rpow, ←Real.rpow_neg (mul_pos n (e.trans_le l)).le]
  refine (Real.rpow_le_rpow_of_nonpos (mul_pos n e)
    (mul_le_mul_of_nonneg_left l n.le) (by norm_num : -(1/2:ℝ) ≤ 0)).trans_eq ?_
  rw [show N*N^(-1/2-μ) = N^(1+(-1/2-μ)) by rw [Real.rpow_add n,Real.rpow_one],
    ←Real.rpow_mul n.le]
  congr 1
  ring

lemma uniform (m : 130*μ < 1) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ r q : ℝ, N^(-1/2-μ) ≤ r → N^(-32*μ) ≤ q →
    (Real.sqrt (N*r))⁻¹ ≤ ε*q := by
  filter_upwards [Route.constants (1/ε) (by positivity)
    (show -1/4+μ/2 < -32*μ by linarith),eventually_gt_atTop (0:ℝ)] with N k np
  intro r q l z
  rw [one_div,inv_mul_le_iff₀ ep] at k
  exact (potential np l).trans (k.trans (mul_le_mul_of_nonneg_left z ep.le))

end
end CoulombR12.OneKernel
