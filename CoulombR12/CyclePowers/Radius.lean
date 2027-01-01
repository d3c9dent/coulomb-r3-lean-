import CoulombR12.CyclePowers.Theta
import CoulombR12.UnmarkedTable.Fixed
import CoulombR12.RetainedForce.Width

/-! The original N^(16μ₁) gain, the uniform quarter-width cutoff and the smallness of P_c on the fast range. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
variable {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {cal : Calibration B} {N M C K Q q x y b μ δ ι : ℝ}

open UnmarkedTable (fixedP)

lemma positive : 0 < μ₁ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
lemma angles : 0 < ι₀ := by norm_num [ι₀,μ₀,Tree.d₀,Fan.η]
lemma tiny : 200*μ₁ < 1/4 := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]

lemma radius_bound (np : 0 < N) (floor : N^(-32*μ₁) ≤ 2*Q) :
    radius N Q ≤ 2*Marks.raw N (16*μ₁) := by
  have l := Real.rpow_pos_of_pos np (-32*μ₁)
  have qp : 0 < Q := by linarith
  apply le_of_sq_le_sq _ (by unfold Marks.raw;positivity)
  rw [radius_sq np qp,mul_pow,Marks.raw_sq np,←Real.rpow_add np,
    show 16*μ₁+16*μ₁ = -(-32*μ₁) by ring,Real.rpow_neg np.le]
  field_simp
  rw [←neg_mul]
  linarith

theorem reach (C ε : ℝ) (cn : 0 ≤ C) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N^(-32*μ₁) ≤ 2*Q →
      C*radius N Q ≤ ε * fixedP N μ₁ := by
  filter_upwards [Route.constants (2*C/ε) (by positivity)
      (show -(1/2:ℝ)+16*μ₁ < -(1/2)+24*μ₁ by linarith [positive]),
    eventually_gt_atTop (0:ℝ)] with N l np Q floor
  rw [div_mul_eq_mul_div,div_le_iff₀ ep] at l
  exact (mul_le_mul_of_nonneg_left (radius_bound np floor) cn).trans
    (by unfold fixedP Marks.raw;linarith only [l])

lemma available_width (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N^(-32*μ₁) ≤ 2*Q →
    RetainedForce.width N Q ≤ ε := by
  filter_upwards [RetainedForce.room (1/2) ε (by norm_num) ep,
    Route.constants 8 (by norm_num) (show (1/2:ℝ) < 1-96*μ₁ by linarith [tiny,positive]),
    eventually_gt_atTop (0:ℝ)] with N a b np Q floor
  apply a
  have h := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) floor 3
  rw [←Real.rpow_mul_natCast np.le,show -32*μ₁*(↑(3:ℕ):ℝ) = -96*μ₁ by push_cast;ring] at h
  rw [show N^(1-96*μ₁) = N*N^(-96*μ₁) by rw [sub_eq_add_neg,Real.rpow_add np,Real.rpow_one,←neg_mul]] at b
  linarith only [b,mul_le_mul_of_nonneg_left h np.le]

lemma negligible (C ε : ℝ) (cn : 0 ≤ C) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N^(-32*μ₁) ≤ 2*Q →
      C*fixedP N μ₁ < ε*Q := by
  filter_upwards [Route.constants (4*C/ε) (by positivity)
    (show -(1/2:ℝ)+24*μ₁ < -32*μ₁ by linarith [tiny,positive]),
    eventually_gt_atTop (0:ℝ)] with N g np Q floor
  rw [div_mul_eq_mul_div,div_le_iff₀ ep] at g
  unfold fixedP Marks.raw
  have q : 0 < Q := by linarith [Real.rpow_pos_of_pos np (-32*μ₁)]
  linarith only [g,mul_le_mul_of_nonneg_left floor ep.le,mul_pos ep q]

end
end CoulombR12.CyclePowers
