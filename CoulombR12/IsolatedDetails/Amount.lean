import CoulombR12.IsolatedDetails.Ray

/-! After fixing the path differences, the actual two-date integral is bounded by the minimum of the phase mass and the separated-pair cost, plus the cubic error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open IsolatedDate
open ShortFlow (Sizes)
open Returns (Threshold Weights returnCondition)
variable {a T s t r d L C M p q D Q u v H E J B A b η R : ℝ} {m : ℕ}
  {F : FlowData a T} {K : Set PhasePoint} {W : Weights}
  {V : Type} [Fintype V] [DecidableEq V] {P U : V → ℝ}
set_option linter.unusedSectionVars false

theorem cubic (lp : 0 < L) (qp : 0 < Q) (an : 0 ≤ A) :
    (L+A)^3/(Q*L^3) ≤ 4*(1/Q+A^3/(Q*L^3)) := by
  field_simp
  linarith only [mul_nonneg (show 0 ≤ L+A by positivity) (sq_nonneg (L-A))]

theorem fixed (F : FlowData a T) (mk : MeasurableSet K)
    (sub : K ⊆ closedBall (0:PhasePoint) R) (pay : PairPrice F K M d b E)
    (mp : 1 ≤ M) (ep : 1 ≤ E) (rp : 0 < r) (cap : r ≤ M^2)
    (qp : 0 < Q) (lp : 0 < L) (bl : b ≤ L) (up : 0 < q) (an : 0 ≤ A) (hn : 0 ≤ H) :
    (∫⁻ w, ticket F K M d r Q L q A H w) ≤
      ENNReal.ofReal (allowance M R * E * H * (min (Q^2/L^3) (1/Q)+A^3/(Q*L^3))) := by
  have m := mass_nonneg M R
  have p := pair_nonneg M
  have j := zero_lt_one.trans_le ep
  have l := allowance_pos M R
  have k := le_mul_of_one_le_right l.le ep
  rcases le_total (Q^2/L^3) (1/Q) with h|h
  · rw [min_eq_left h]
    refine (IsolatedDate.mass F mk sub mp rp qp lp hn d q A).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      ((show massFee M R ≤ allowance M R by unfold allowance;linarith).trans k) hn)
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  rw [min_eq_right h]
  refine (IsolatedDate.pair F mk pay rp cap qp lp bl up an hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (cubic lp qp an) (by positivity :
    0 ≤ pairFee M * E * H)).trans ?_
  rw [←mul_assoc,show pairFee M * E * H * 4 = 4*pairFee M * E * H by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold allowance;linarith) j.le) hn) (by positivity)

end
end CoulombR12.IsolatedDetails
