import CoulombR12.KernelDetails.Single

/-! The smooth (1+q d / λ)^(−3/2) profile and the sharp minimum used in the square estimate agree up to an absolute constant, off the null diagonal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

def smooth (lam q d : ℝ) := q/lam * (1+q*d/lam)^(-(3/2):ℝ)

def piece (lam q d : ℝ) :=
  min (q/lam^2) ((Real.sqrt (q*lam) * (d*Real.sqrt d))⁻¹)

lemma smooth_sq (lp : 0 < lam) (qp : 0 < q) (dp : 0 < d) :
    smooth lam q d ^ 2 = (q/lam)^2 / (1+q*d/lam)^3 := by
  unfold smooth
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
  rw [show (-(3/2:ℝ)*(↑(2:ℕ):ℝ)) = -(↑(3:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,←div_eq_mul_inv]

lemma piece_sq (lp : 0 < lam) (qp : 0 < q) (dp : 0 < d) :
    (lam * piece lam q d)^2 = (q/lam)^2 / (max 1 (q*d/lam))^3 := by
  let a := q/lam^2
  let b := (Real.sqrt (q*lam) * (d*Real.sqrt d))⁻¹
  have an : 0 ≤ a := by unfold a;positivity
  have bn : 0 ≤ b := by unfold b;positivity
  have e : (lam*a)^2 = (q/lam)^2 := by unfold a;field_simp
  have f : (lam*b)^2 = (q/lam)^2 / (q*d/lam)^3 := by
    unfold b
    rw [mul_pow,inv_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt dp.le]
    field_simp
  have m : (lam * min a b)^2 = min ((lam*a)^2) ((lam*b)^2) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h lp.le) 2)]
    rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h lp.le) 2)]
  rw [show piece lam q d = min a b by rfl,m,e,f]
  rcases le_total 1 (q*d/lam) with h|h
  · rw [max_eq_right h,min_eq_right (div_le_self (by positivity) (one_le_pow₀ h))]
  rw [max_eq_left h,one_pow,div_one,min_eq_left]
  exact le_div_self (by positivity) (by positivity) (pow_le_one₀ (by positivity) h)

theorem profile (lp : 0 < lam) (qp : 0 < q) (dp : 0 < d) :
    smooth lam q d ≤ lam * piece lam q d ∧ lam * piece lam q d ≤ 3*smooth lam q d := by
  let u := q*d/lam
  have up : 0 < u := by unfold u;positivity
  have pn : 0 ≤ piece lam q d := by unfold piece;positivity
  have sn : 0 ≤ smooth lam q d := by unfold smooth;positivity
  have e : max 1 u ≤ 1+u := max_le (le_add_of_nonneg_right up.le) (le_add_of_nonneg_left zero_le_one)
  have k : 1+u ≤ 2 * max 1 u := by linarith only [le_max_left 1 u,le_max_right 1 u]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [piece_sq lp qp dp,smooth_sq lp qp dp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) e 3)
  apply le_of_sq_le_sq _ (by positivity)
  rw [piece_sq lp qp dp,mul_pow,smooth_sq lp qp dp,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have w : (1+u)^3 ≤ 3^2 * (max 1 u)^3 := by
    linarith only [pow_le_pow_left₀ (by positivity) k 3,
      show 0 ≤ (max 1 u)^3 by positivity]
  exact (mul_le_mul_of_nonneg_left w (sq_nonneg (q/lam))).trans_eq (by ring)

end
end CoulombR12.KernelDetails
