import CoulombR12.Fan.Scales

/-! Recover the two columns of encounter:table with the dyadic factor two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnmarkedTable
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {N a b x y z v u w τ ξ δ j h r B L K C β ψ : ℝ}

lemma product (n : 0 < N) (p : 0 < x) (y_le : y ≤ x)
    (hi : x ≤ 2*N^a) (lo : N^z ≤ x*y) :
    N^(z/2) ≤ 2*N^a ∧ N^(-(a-z)) ≤ 2*y := by
  constructor
  · apply le_trans _ hi
    apply le_of_sq_le_sq _ p.le
    rw [←Real.rpow_mul_natCast n.le,show z/2*(↑(2:ℕ):ℝ) = z by push_cast;ring,
      sq x]
    exact lo.trans (mul_le_mul_of_nonneg_left y_le p.le)
  have q : 0 ≤ y := nonneg_of_mul_nonneg_right ((Real.rpow_pos_of_pos n z).le.trans lo) p
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos n a)
  rw [←Real.rpow_add n,show a + -(a-z) = z by ring]
  exact lo.trans ((mul_le_mul_of_nonneg_right hi q).trans_eq (by ring))

lemma large (n : 1 ≤ N) (kn : 1 ≤ K) (hi : x ≤ 2*N^a) (f : u ≤ K*x)
    (lo : N^v ≤ u ∨ N^v ≤ 2*N^b) :
    N^v ≤ 2*K*N^(max a b) := by
  have np := zero_lt_one.trans_le n
  rcases lo with h|h
  · have z := hi.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le n (le_max_left a b)) (by norm_num))
    exact (h.trans f).trans ((mul_le_mul_of_nonneg_left z (zero_le_one.trans kn)).trans_eq
      (by ring))
  exact h.trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le n (le_max_right a b))
    (Real.rpow_nonneg np.le _) (by linarith))

end
end CoulombR12.UnmarkedTable
