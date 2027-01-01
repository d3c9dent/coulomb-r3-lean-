import CoulombR12.AdjacentChange.Change

/-! Temporal shear with the unchanged pair position. The speed error is uniformly little-o of the dyadic speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AdjacentChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open ClampedField
open Returns (Threshold)
open scoped Interval
variable {N C ε M H T c q p u σ t l r v a K : ℝ} {R : Scale}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {f : Profile P e.left e.right} {cal : Calibration B}

/-- The shift of relative position under the negative shear is bounded by
the size of the observation time times the sum of the two velocity errors. -/
lemma shear (d : 0 ≤ H) (y : R3) (h : R.small ≤ 1/4)
    (hs : σ ∈ Icc 0 H) (hl : l ≤ H) (hr : r ≤ H) (w : R3 × R3)
    (slip : |t| * R.q ≤ C * R.p)
    (ang : 1/(R.n*R.p*R.q^2) ≤ 8*R.n^(-2*ι₀)) :
    let z := R.effective d y h σ l r w
    ‖(y+t • (z.1-z.2))-(y+t • (w.1-w.2))‖ ≤
      (64/R.c^2)*R.n^(-2*ι₀)*(C*R.p) := by
  have u := (velocities d y h hs hl hr w).2
  dsimp only
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left
    (angle_cost ang) (by norm_num))) (abs_nonneg t)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left slip
    (show 0 ≤ (64/R.c^2)*R.n^(-2*ι₀) by positivity [R.hn]))

lemma angle_room (c ε : ℝ) (cp : 0 < c) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ R : Scale, R.n = N → R.c = c →
      1/(R.n*R.p*R.q^2) ≤ 8*N^(-2*ι₀) → 2*R.impulse ≤ ε*R.q := by
  filter_upwards [Route.constants ((64/c^2)/ε) (by positivity)
    (show -2*ι₀ < 0 by linarith [CyclePowers.angles])] with N z R rn rc a
  subst N
  rw [div_mul_eq_mul_div,div_le_iff₀ ep,Real.rpow_zero,one_mul] at z
  have v := angle_cost a
  rw [rc] at v
  simp only [div_eq_mul_inv] at v z
  linarith only [v,mul_le_mul_of_nonneg_right z R.hq.le]

end
end CoulombR12.AdjacentChange
