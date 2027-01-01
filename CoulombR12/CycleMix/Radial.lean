import CoulombR12.CycleMix.Truncate

/-! Physical radius identities for the one-sided weak integral. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

lemma radial_sq (np : 0 < N) (q : 0 < Q) (w : 0 ≤ W) (H : ℝ) :
    (H*Real.sqrt (N*W) * (H*Passages.radius N Q))^2 = H^4*(W/Q) := by
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),radius_sq np q]
  field_simp

lemma radial_schwarz (np : 0 < N) (q : 0 < Q) (w : 0 ≤ W) (H : ℝ) :
    (N*Q)*(H*Passages.radius N Q * (H*Real.sqrt (W/N))) = H^2*Real.sqrt (Q*W) := by
  rw [Passages.radius,Real.sqrt_div w,Real.sqrt_mul q.le]
  have a := Real.sqrt_pos_of_pos np
  have b := Real.sqrt_pos_of_pos q
  have e₁ := Real.sq_sqrt np.le
  have e₂ := Real.sq_sqrt q.le
  field_simp
  ring_nf
  simp only [e₁,e₂]
  ring

lemma radial_trace (np : 0 < N) (q : 0 < Q) (u : Q ≤ 1) (w : 0 ≤ W) (hp : 0 ≤ H) :
    Real.sqrt (N*Q) * (H*Real.sqrt (W/N)) ≤ H*Real.sqrt W := by
  rw [mul_left_comm,← Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hp
  rw [show N*Q*(W/N) = Q*W by field_simp]
  exact mul_le_of_le_one_left w u


end
end CoulombR12.CycleMix
