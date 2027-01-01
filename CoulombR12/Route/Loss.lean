import CoulombR12.Route.Rates

/-! Uniform absorption for a whole short section, including both density factors and all unused path masses. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {C A D M R T s t p q N η : ℝ}

theorem uniform (an : 0 ≤ A) (cn : 0 ≤ C) (mn : 0 ≤ M) (q : ℝ) (z : Initial.ud < s) :
    ∀ᶠ N : ℝ in atTop, major A q N * major A q N * ENNReal.ofReal (C*N^(-s)) *
      ENNReal.ofReal M^300 ≤ ENNReal.ofReal (gain N) := by
  filter_upwards [absorb (A*A*C*M^300) (q+q) (by positivity) (neg_lt_neg z),
    eventually_gt_atTop (1:ℝ)] with N h n
  have u := Real.log_pos n
  have v := zero_lt_one.trans n
  unfold major gain
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_pow mn,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add u] at h
  exact le_trans (by exact le_of_eq (by ring)) h

theorem both (an : 0 ≤ A) (cn : 0 ≤ C) (mn : 0 ≤ M) (q : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ η : ℝ, 0 ≤ η → η ≤ wide N →
      major A q N * major A q N * ENNReal.ofReal (C*η^(0.01:ℝ)) *
        ENNReal.ofReal M^300 ≤ ENNReal.ofReal (gain N) := by
  filter_upwards [uniform an cn mn q slack,eventually_gt_atTop (0:ℝ)] with N h n
  intro η p b
  refine le_trans ?_ h
  have z : η^(0.01:ℝ) ≤ N^(-(0.000002*0.01:ℝ)) := by
    refine (Real.rpow_le_rpow p b (show (0:ℝ) ≤ 0.01 by norm_num)).trans_eq ?_
    rw [wide,←Real.rpow_mul n.le,neg_mul]
  exact mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left z cn))) le_rfl


end
end CoulombR12.Route
