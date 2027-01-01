import CoulombR12.ExactScales.Pin
import CoulombR12.CoreEstimate.Core

/-! The quarter-power half-width, an eventual bound uniform over the entire unmarked speed range and its exterior price. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

def width (N Q : ℝ) := (N*Q^3)^(-(1/4:ℝ))

lemma width_pos (np : 0 < N) (qp : 0 < Q) : 0 < width N Q := by
  unfold width;positivity

lemma width_sq (np : 0 < N) (qp : 0 < Q) :
    Q*width N Q^2 = Passages.radius N Q := by
  rw [Passages.radius_res np qp,width,←Real.rpow_mul_natCast (by positivity),
    show -(1/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2) by norm_num,
    Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow,div_eq_mul_inv,Passages.effective]

lemma room (δ ε : ℝ) (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N^δ ≤ N*Q^3 → width N Q ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Route.constants (1/ε) (by positivity) (show δ*(-(1/4:ℝ)) < 0 by linarith)] with N np l
  intro Q m
  unfold width
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) m (by norm_num)).trans ?_
  rw [←Real.rpow_mul np.le]
  rwa [Real.rpow_zero,one_div,inv_mul_le_iff₀ ep,mul_one] at l

lemma tail_price (np : 0 < N) (qp : 0 < Q) (hp : 0 < H)
    (long : Passages.radius N Q ≤ Q*H) :
    1/(N*Q^2*H) ≤ Passages.radius N Q := by
  have h := Passages.radius_sq np qp
  have r := Passages.Marks.radius_pos np qp
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right r.le ((div_le_one
    (mul_pos qp hp)).mpr long))
  rw [←mul_div_assoc,←sq,h]
  ring

end
end CoulombR12.RetainedForce
