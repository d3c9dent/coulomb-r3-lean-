import CoulombR12.KeplerDetails.Motion

/-! Exact integrals for one side of the impulse tail and the core first moment, including a core of zero length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {K : KeplerSolution} {N C Q H T a b t u p c m L : ℝ}
set_option synthInstance.maxSize 8192

theorem inverse_square (np : 0 < N) (qp : 0 < Q) (hp : 0 < H) :
    (∫ d : ℝ in Ioi H, 1/(N*(d*Q)^2)) = 1/(N*Q^2*H) := by
  have h : (∫ d : ℝ in Ioi H, 1/(N*(d*Q)^2)) =
      ∫ d : ℝ in Ioi H, (1/(N*Q^2))*d^(-2:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro d hd
    have dp := hp.trans hd
    dsimp only
    rw [Real.rpow_neg dp.le,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [h,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp,
    show (-2+1:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

lemma primitive (np : 0 < N) (pp : 0 < p) (qp : 0 < Q) (tp : 0 ≤ t) :
    HasDerivAt (fun d : ℝ => d^2 / (2*N*p*(p+Q*d)^2)) (t/(N*(p+Q*t)^3)) t := by
  have r : HasDerivAt (fun d : ℝ => p+Q*d) Q t := by
    simpa using ((hasDerivAt_id' t).const_mul Q).const_add p
  refine (((hasDerivAt_id' t).pow 2).div ((r.pow 2).const_mul (2*N*p)) (show 2*N*p*(p+Q*t)^2 ≠ 0 by positivity)).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem moment (np : 0 < N) (pp : 0 < p) (qp : 0 < Q) (hp : 0 ≤ H) :
    (∫ d : ℝ in (0:ℝ)..H, d/(N*(p+Q*d)^3)) = H^2/(2*N*p*(p+Q*H)^2) ∧
    H^2/(2*N*p*(p+Q*H)^2) ≤ pulseTheta N p Q / 2 := by
  have g : ContinuousOn (fun d : ℝ => p+Q*d) (Icc 0 H) := by fun_prop
  have r : ∀ d ∈ Icc 0 H, 0 < p+Q*d := fun d hd =>
    by have := hd.1; positivity
  have c : ContinuousOn (fun d : ℝ => d^2 / (2*N*p*(p+Q*d)^2)) (Icc 0 H) :=
    (continuousOn_id.pow 2).div (continuousOn_const.mul (g.pow 2))
      fun d hd => (mul_pos (show 0 < 2*N*p by positivity) (pow_pos (r d hd) 2)).ne'
  have v : ContinuousOn (fun d : ℝ => d/(N*(p+Q*d)^3)) (Icc 0 H) :=
    continuousOn_id.div (continuousOn_const.mul (g.pow 3))
      fun d hd => (mul_pos np (pow_pos (r d hd) 3)).ne'
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp c
      (fun _ h => primitive np pp qp h.1.le)
      (v.mono (by rw [uIcc_of_le hp])).intervalIntegrable]
    simp
  · unfold pulseTheta
    field_simp
    nlinarith [mul_nonneg hp (mul_pos pp qp).le]

end
end CoulombR12.KeplerDetails
