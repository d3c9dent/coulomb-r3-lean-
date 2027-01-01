import CoulombR12.LaunchDetails.Log

/-! The variable-radius error is o(s_N) uniformly wherever P_x ≤ 1, before any extension of the integration domain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Filter Asymptotics
variable {n m : ℕ} {x τ C ψ v N r : ℝ}

open Returns
variable {δ κ : ℝ} {u f g : ℕ → ℝ}

def variable_scale (n : ℕ) (x v : ℝ) := (n:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^(x/2+v/10)

lemma comparison_eq (hn : 0 < (n:ℝ)) (x v τ : ℝ) :
    variable_scale n x v * (n:ℝ)^(τ-v/10) =
      (n:ℝ)^(-(1/2:ℝ)+x/2+τ) := by
  rw [variable_scale,←Real.rpow_add hn,←Real.rpow_add hn]
  congr 1
  ring

variable {W : Weights} {μ : Measure PhasePoint}

theorem negligible (S : Threshold W μ) {X : ℕ → ℝ}
    (bound : ∀ᶠ n in atTop, variable_scale n (X n) v ≤ 1)
    (t : τ < v/10) (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * variable_scale n (X n) v * (n:ℝ)^(τ-v/10))
      =o[atTop] S.s := by
  have g := (subpower_log C r).mul S.slow (fun n : ℕ => inv_nonneg.mpr (S.pos n).le)
  have d := g.absorb (sub_pos.mpr t)
  apply isLittleO_iff.mpr
  intro ε ep
  filter_upwards [bound,d.eventually (gt_mem_nhds ep)] with n b h
  have z := S.pos n
  have q : 0 ≤ variable_scale n (X n) v := by unfold variable_scale;positivity
  have j : 0 ≤ ‖C * Real.log (n:ℝ)^r‖ * (S.s n)⁻¹ := by positivity
  simp only [max_eq_right j,neg_sub] at h
  rw [norm_mul,norm_mul,Real.norm_of_nonneg q,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.norm_of_nonneg z.le]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) b)
    (by positivity)) ?_
  rw [←div_le_iff₀ z,div_eq_mul_inv,mul_right_comm]
  exact h.le

end
end CoulombR12.LaunchDetails
