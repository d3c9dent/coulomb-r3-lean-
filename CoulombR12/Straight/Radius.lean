import CoulombR12.SingularMoment.Radial

/-! A straight passage and the primitive of its inverse cubed distance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Straight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval ContDiff
variable {n : ℕ} {t u b r d w N : ℝ} {p v : R3}

def radius (b w t : ℝ) := Real.sqrt (b^2+(w*t)^2)
def coeff (b w t : ℝ) := (radius b w t ^ 3)⁻¹
def primitive (b w t : ℝ) := t / radius b w t / b^2

lemma square (b w t : ℝ) : radius b w t ^ 2 = b^2+(w*t)^2 :=
  Real.sq_sqrt (by positivity)

lemma lower (b w t : ℝ) : b ≤ radius b w t :=
  le_trans (le_abs_self b) (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))

lemma even (b w t : ℝ) : radius b w (-t) = radius b w t := by
  simp [radius]

lemma norm_eq (h : ⟪p,v⟫ = 0) (t : ℝ) : ‖p+t • v‖ = radius ‖p‖ ‖v‖ t := by
  rw [←Real.sqrt_sq (norm_nonneg _),norm_add_sq_real,real_inner_smul_right,h,norm_smul,
    Real.norm_eq_abs,mul_pow, sq_abs]
  unfold radius
  congr 1
  ring

lemma inverse (bp : 0 < b) (wp : 0 < w) :
    Integrable (fun t : ℝ => (radius b w t ^ 2)⁻¹) := by
  have i := (integrable_inv_one_add_mul_sq (div_ne_zero wp.ne' bp.ne')).const_mul (b^2)⁻¹
  refine i.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [square,← mul_inv]
  congr 1
  field_simp

lemma integrable (bp : 0 < b) (wp : 0 < w) : Integrable (coeff b w) := by
  refine ((inverse bp wp).const_mul b⁻¹).mono' (by unfold coeff radius;fun_prop) ?_
  filter_upwards with t
  have q := bp.trans_le (lower b w t)
  rw [coeff,Real.norm_of_nonneg (by positivity),←mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [pow_succ _ 2]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (lower b w t) (sq_nonneg _))

lemma derivative (bp : 0 < b) (w t : ℝ) :
    HasDerivAt (primitive b w) (coeff b w t) t := by
  have z := bp.trans_le (lower b w t)
  have g : HasDerivAt (radius b w)
      ((2*(w*t)*w)/(2*radius b w t)) t := by
    have k := ((((hasDerivAt_id' t).const_mul w).pow 2).const_add (b^2)).sqrt
      (by dsimp;positivity)
    unfold radius
    simpa using k
  convert ((hasDerivAt_id' t).div g z.ne').div_const (b^2) using 1
  · rfl
  unfold coeff
  field_simp
  nlinarith [square b w t]

end
end CoulombR12.Straight
