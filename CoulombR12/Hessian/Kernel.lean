import CoulombR12.Classical.Density

/-! A Lipschitz approximation of the Coulomb kernel away from a small ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hessian
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T s t r δ : ℝ} {x y : R3} {g : ℝ → PhasePoint → G}
  {P : Density T}

/-- A regularization used only to prove continuity of the field derivative. -/
def far (r : ℝ) (z : R3) : R3 := ((max r ‖z‖)^3)⁻¹ • z
def price (r : ℝ) : ℝ := 4*(r^3)⁻¹

lemma far_eq (h : r ≤ ‖x‖) : far r x = coulombK x := by
  rw [far,max_eq_right h,coulombK]

lemma far_bound (p : 0 < r) (x : R3) : ‖far r x‖ ≤ ‖coulombK x‖ := by
  by_cases z : x = 0
  · simp [z,far]
  rw [far,coulombK,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity :
    0 ≤ (max r ‖x‖ ^ 3)⁻¹),Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 3)⁻¹)]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg x) (le_max_right ..) 3))
    (norm_nonneg _)

lemma scalar (hp : 0 < r) (h : r ≤ s) :
    ((r^3)⁻¹-(s^3)⁻¹)*r ≤ 3*(r^3)⁻¹*(s-r) := by
  have sp := hp.trans_le h
  field_simp
  nlinarith only [show 0 ≤ (s-r)^2*(3*s^2+2*s*r+r^2) by positivity]

lemma ordered (dp : 0 < δ) (h : ‖x‖ ≤ ‖y‖) :
    ‖far δ x - far δ y‖ ≤ price δ * ‖x-y‖ := by
  let a := max δ ‖x‖
  let b := max δ ‖y‖
  have lo : δ ≤ a := le_max_left ..
  have ap := dp.trans_le lo
  have ab : a ≤ b := max_le_max le_rfl h
  have u : b-a ≤ ‖x-y‖ := by
    rw [sub_le_iff_le_add]
    refine max_le (lo.trans (le_add_of_nonneg_left (norm_nonneg _))) ?_
    exact (sub_le_iff_le_add.mp ((norm_sub_norm_le y x).trans_eq (norm_sub_rev ..))).trans
      (add_le_add le_rfl (le_max_right ..))
  have v := inv_anti₀ (pow_pos ap 3) (pow_le_pow_left₀ ap.le ab 3)
  have l := inv_anti₀ (pow_pos dp 3) (pow_le_pow_left₀ dp.le lo 3)
  have e : far δ x - far δ y =
      ((a^3)⁻¹-(b^3)⁻¹) • x + (b^3)⁻¹ • (x-y) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]; rfl
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr v),
    Real.norm_of_nonneg (by positivity [ap.trans_le ab] : 0 ≤ (b^3)⁻¹)]
  have w := (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ a from le_max_right ..)
    (sub_nonneg.mpr v)).trans (scalar ap ab)
  unfold price
  linarith only [w,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (a^3)⁻¹),
    mul_le_mul_of_nonneg_right l (norm_nonneg (x-y)),
    mul_le_mul_of_nonneg_right v (norm_nonneg (x-y))]

theorem far_lip (dp : 0 < δ) (x y : R3) : ‖far δ x - far δ y‖ ≤ price δ * ‖x-y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact ordered dp h
  rw [norm_sub_rev,norm_sub_rev x]
  exact ordered dp h

end
end CoulombR12.Hessian
