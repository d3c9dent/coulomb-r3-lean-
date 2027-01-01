import CoulombR12.Passages.Physical

/-! Use the radial comparison on the main interval with the exact dimensionless distance from the time of closest approach. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

variable (F : Profile P i j)

def x (t : ℝ) := |t-F.tau| / F.h

lemma x_nn (t : ℝ) : 0 ≤ x F t := div_nonneg (abs_nonneg _) F.h_pos.le

lemma radial (t : ℝ) : F.p + F.Q * |t-F.tau| = F.p * (1+x F t) := by
  have pp := F.p_pos
  have qp := F.hQ
  unfold x Profile.h
  field_simp

lemma compare (n : ℕ) (ht : t ∈ Icc 0 P.t₁) (hl : |t-F.tau| ≤ F.lag) :
    (P.N * (F.p * (1+x F t))^n)⁻¹ / F.C^n ≤ (P.N * P.r i j t ^ n)⁻¹ ∧
    (P.N * P.r i j t ^ n)⁻¹ ≤ (P.N * (F.p * (1+x F t))^n)⁻¹ / F.c^n := by
  have np := P.hN
  have pp := F.p_pos
  have xp := x_nn F t
  have rp := F.hsep t ht
  have cp := F.hc
  have Cp := F.hC
  have u : P.r i j t ≤ F.C * (F.p + F.Q * |t-F.tau|) := F.upper t ht
  have l := F.near t ht hl
  rw [radial] at u l
  have eq (a : ℝ) : (P.N * (F.p * (1+x F t))^n)⁻¹ / a^n =
      (P.N * (a * (F.p * (1+x F t)))^n)⁻¹ := by
    rw [mul_pow a,←mul_assoc, mul_right_comm,div_eq_mul_inv,←mul_inv]
  rw [eq,eq]
  constructor
  · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le u n) np.le)
  · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l n) np.le)

end
end CoulombR12.DensityDetails
