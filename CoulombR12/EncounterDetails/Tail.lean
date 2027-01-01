import CoulombR12.Scattering.Radius

/-! Both terms outside the full half core cost at most one natural radius each. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EncounterDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Scattering
open KeplerVolume (state)
open scoped Interval RealInnerProductSpace
variable {t σ N Q A p r s H P : ℝ} {z : PhasePoint} {x v : R3}

open Passages

theorem tail (np : 0 < N) (qp : 0 < Q) (m : 1 ≤ effective N Q)
    (u : radius N Q ≤ P) :
    Q/(effective N Q * halfCore N Q) + 1/(N*Q*P) ≤ 2*radius N Q := by
  have a : 0 < effective N Q := zero_lt_one.trans_le m
  have b : 0 < radius N Q := by unfold radius; positivity
  have h : Real.sqrt (effective N Q) ≤ effective N Q * halfCore N Q := by
    rw [Real.sqrt_eq_rpow,halfCore,mul_comm,← Real.rpow_add_one a.ne']
    exact Real.rpow_le_rpow_of_exponent_le m (by norm_num)
  have c : Q/(effective N Q * halfCore N Q) ≤ radius N Q := by
    rw [radius_res np qp]
    exact div_le_div_of_nonneg_left qp.le (by positivity) h
  have d : 1/(N*Q*P) ≤ radius N Q := by
    have p := b.trans_le u
    rw [←div_div,one_div,←radius_sq np qp,div_le_iff₀ p,sq]
    exact mul_le_mul_of_nonneg_left u b.le
  linarith

theorem cost (np : 0 < N) (qp : 0 < Q) (m : 1 ≤ effective N Q)
    (u : radius N Q ≤ P) {C : ℝ} (h : 0 ≤ C) :
    C*(Q/(effective N Q * halfCore N Q) + 1/(N*Q*P)) ≤ (2*C)*radius N Q :=
  (mul_le_mul_of_nonneg_left (tail np qp m u) h).trans_eq (by ring)

end
end CoulombR12.EncounterDetails
