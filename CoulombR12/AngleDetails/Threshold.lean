import CoulombR12.AngleDetails.Weight

/-! Both strict powers from a large deflection and the two lower powers at an interval test, with the factor two reserved for the tail. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AngleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {N Q θ A B C D c x y z t M T Tbar R L W ε d w U V : ℝ}
set_option synthInstance.maxSize 8192

variable (p : LocalTestParams)

lemma strict (hn : 1 < N) (speed : N^(-(1/3:ℝ)) ≤ Q) :
    max (N^(1-p.rhoStar)*Q^2) (N^p.lamStar) < N^(1-3*p.chi)*Q^2 := by
  have np := zero_lt_one.trans hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  apply max_lt
  · exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hn
      (by linarith [p.three_chi_lt_rhoStar])) (pow_pos qp _)
  have a := Real.rpow_lt_rpow_of_exponent_lt hn p.one_sub_three_chi_sub_two_thirds_gt_lamStar
  refine a.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg np.le _) speed 2) (Real.rpow_nonneg np.le _)))
  rw [←Real.rpow_natCast,←Real.rpow_mul np.le,←Real.rpow_add np]
  exact le_of_eq (by congr 1; push_cast; ring)

lemma onset (hn : 1 ≤ N) (speed : N^(-(1/3:ℝ)+p.nu) ≤ Q) :
    max (N^(2*p.lam)) (N^(-(1/10:ℝ))) ≤ N^(1/3+2*p.nu-4*p.chi) ∧
    N^(1/3+2*p.nu-4*p.chi) ≤ N^(1-4*p.chi)*Q^2 := by
  have np := zero_lt_one.trans_le hn
  constructor
  · apply max_le
    · apply Real.rpow_le_rpow_of_exponent_le hn
      have h := p.hlam_lt
      norm_num at h
      unfold LocalTestParams.chi
      linarith [p.hnu_pos]
    · apply Real.rpow_le_rpow_of_exponent_le hn
      unfold LocalTestParams.chi
      linarith [p.hnu_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg np.le _) speed 2) (Real.rpow_nonneg np.le _))
  rw [←Real.rpow_natCast,←Real.rpow_mul np.le,←Real.rpow_add np]
  exact le_of_eq (by congr 1; push_cast; ring)

theorem gain (ap : 0 < A) (cp : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ Q θ w : ℝ, N^(-(1/3:ℝ)) ≤ Q → N^(-p.chi) ≤ θ →
      (A * Real.log N)⁻¹ * (c * (N * Q^2 * θ^2)) ≤ w →
      max (N^(1-p.rhoStar)*Q^2) (N^p.lamStar) < N^(1-3*p.chi)*Q^2 ∧
      N^(1-3*p.chi)*Q^2 < w ∧ 2 * (N^(1-4*p.chi)*Q^2) < w := by
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_log_lt_power p.chi_pos
    (show 0 < 2*A/c by positivity)] with N hn s Q θ w speed angle lower
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  have g : N^(-p.chi) ≤ c/(2*A*Real.log N) := by
    rw [Real.rpow_neg np.le]
    field_simp
    field_simp at s
    linarith
  have h := local_angle_weight np qp.le angle g
    ((Real.rpow_nonneg np.le _).trans angle) (w:=w/2)
    (by refine le_trans ?_ (div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ) ≤ 2))
        exact le_of_eq (by field_simp))
  have v : N^(1-4*p.chi)*Q^2 < N^(1-3*p.chi)*Q^2 :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hn (by linarith [p.chi_pos]))
      (pow_pos qp _)
  have x : 0 < N^(1-3*p.chi)*Q^2 := by positivity
  exact ⟨strict p hn speed,by linarith,by linarith⟩

end
end CoulombR12.AngleDetails
