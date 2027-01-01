import CoulombR12.ClampedField.Backward

/-! A single threshold in N before all scale, state, arm and time choices. The integral of the velocity derivative tends uniformly to zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

namespace Scale
variable (P : Scale)

lemma small_eq : 4*P.small = (4*coeff/P.c^3)*(1/(P.n*P.p*P.q^2)) := by
  unfold small slope
  ring

theorem four_small (c C α ε : ℝ) (hc : 0 < c) (hp : 0 < α) (e : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Scale, P.n = N → P.c = c →
      1/(P.n*P.p*P.q^2) ≤ C*N^(-α) → 4*P.small ≤ min tolerance ε := by
  have ep := lt_min tol_pos e
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop hp).eventually_ge_atTop ((4*coeff/c^3*C)/min tolerance ε)]
    with N np z P _ u l
  rw [small_eq,u]
  apply (mul_le_mul_of_nonneg_left l
    (show 0 ≤ 4*coeff/c^3 from div_nonneg (mul_nonneg (by norm_num) coeff_pos.le)
      (by positivity))).trans
  have t := (div_le_iff₀ ep).mp z
  rw [Real.rpow_neg np.le,←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact t.trans_eq (mul_comm ..)

lemma eligible (h : 4*P.small ≤ tolerance) : P.small ≤ 1/4 := by
  linarith only [h,tol_le]

theorem derivative_small (c C α ε : ℝ) (hc : 0 < c) (hp : 0 < α) (e : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Scale, P.n = N → P.c = c →
      1/(P.n*P.p*P.q^2) ≤ C*N^(-α) →
      ∃ h : P.small ≤ 1/4, ∀ (H : ℝ) (d : 0 ≤ H) (y : R3) (σ : ℝ), σ ∈ Icc 0 H →
        (∀ u : R3, (∫ t in (0:ℝ)..H, ‖fderiv ℝ (P.B d y h σ t) u‖) ≤ ε) ∧
        ∀ s ≤ H, ∀ t ≤ H, ValidChange (P.effective d y h σ s t) := by
  filter_upwards [four_small c C α ε hc hp e] with N l P n u k
  have g := le_min_iff.mp (l P n u k)
  refine ⟨P.eligible g.1,?_⟩
  intro H d y σ hs
  exact ⟨fun v => (P.cycle_force d y _ le_rfl hs v).2.2.trans g.2,
    fun s a t b => P.cycle_eff d y _ hs a b g.1⟩

end Scale

end
end CoulombR12.ClampedField
