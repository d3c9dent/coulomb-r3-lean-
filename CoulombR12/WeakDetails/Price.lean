import CoulombR12.Inflate.Series

/-! Split the minimum expression at the comparison accuracy, including the equality case. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WeakDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 Passages CoulombR3.Section3 Section2.Particles Inflate
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {f : R3 → ℝ}

def cap (N q : ℝ) := min (N^(1/7:ℝ)) (2/q)
def price (N q : ℝ) := cap N q ^ (5/4:ℝ) * (q+tolerance N)^2

lemma cap_pos (hp : 0 < N) (qp : 0 < q) : 0 < cap N q := by
  unfold cap
  positivity

lemma high (hp : 0 < N) (top : tolerance N ≤ q) :
    price N q ≤ 4*2^(5/4:ℝ)*q^(3/4:ℝ) := by
  have a := tol_pos hp
  have qp := a.trans_le top
  have m := Real.rpow_le_rpow (cap_pos hp qp).le (min_le_right (N^(1/7:ℝ)) (2/q))
    (by norm_num : (0:ℝ) ≤ 5/4)
  have l := pow_le_pow_left₀ (add_pos qp a).le (by linarith : q+tolerance N ≤ 2*q) 2
  unfold price
  refine (mul_le_mul m l (sq_nonneg _) (by positivity)).trans_eq ?_
  linarith only [outside qp]

lemma low (hp : 0 < N) (qp : 0 < q) (small : q ≤ tolerance N) :
    price N q ≤ 4*N^((5/28:ℝ)-1/5) := by
  have a := tol_pos hp
  have m := Real.rpow_le_rpow (cap_pos hp qp).le (min_le_left (N^(1/7:ℝ)) (2/q))
    (by norm_num : (0:ℝ) ≤ 5/4)
  have l := pow_le_pow_left₀ (add_pos qp a).le
    (by linarith : q+tolerance N ≤ 2*tolerance N) 2
  unfold price
  refine (mul_le_mul m l (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [show (5/28:ℝ)-1/5 = -(3/140:ℝ) by norm_num,← inside hp]
  ring

end
end CoulombR12.WeakDetails
