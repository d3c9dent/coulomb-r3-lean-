import CoulombR12.Intercept.Moment

/-! Uniform logarithmic loss under the profile deflection bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Intercept
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}
open KeplerVolume (accel)
variable {p Q c T A : ℝ}

def cost (C c A : ℝ) := C + 4/c^2 * A * (1+Real.log (1+A))

lemma log_budget (pp : 0 < p) (qp : 0 < Q) (qu : Q ≤ 1) (nn : 3 ≤ N)
    (tp : 0 ≤ T) (tu : T ≤ 1) (ap : 0 < A) (s : pulseTheta N p Q ≤ A) :
    Real.log (1+Q*T/p) ≤ (1+Real.log (1+A))*Real.log N := by
  have np : 0 < N := by linarith
  have q : Q*T/p ≤ A*N := by
    calc
      _ ≤ 1/p := div_le_div_of_nonneg_right ((mul_le_of_le_one_left tp qu).trans tu) pp.le
      _ = pulseTheta N p Q * Q^2 * N := by unfold pulseTheta;field_simp
      _ ≤ _ := by
        gcongr
        exact (mul_le_of_le_one_right (by unfold pulseTheta;positivity) (pow_le_one₀ qp.le qu)).trans s
  refine (Real.log_le_log (by positivity)
    (show 1+Q*T/p ≤ (1+A)*N by linarith)).trans ?_
  rw [Real.log_mul (by positivity) np.ne',add_mul,one_mul,add_comm]
  exact add_le_add le_rfl (le_mul_of_one_le_right
    (Real.log_nonneg (le_add_of_nonneg_right ap.le)) (one_lt_log_of_three_le nn).le)

lemma bound (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T)
    (qp : 0 < Q) (qu : Q ≤ 1) (pp : 0 < p) (cp : 0 < c) (ap : 0 < A)
    (nn : 3 ≤ K.N) (tu : K.T ≤ 1) (s₀ : pulseTheta K.N p Q ≤ A)
    (pin : ‖K.z s‖ ≤ C*p)
    (lo : ∀ u ∈ uIcc s t, c*(p+Q*|u-s|) ≤ ‖K.z u‖) :
    ‖K.z t - (t-s) • K.v t‖ ≤ cost C c A * Real.log K.N * p := by
  have np := K.hN
  have b := log_budget pp qp qu nn K.hT tu ap s₀
  have k := one_lt_log_of_three_le nn
  have z := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans pin) pp
  have g : 0 ≤ pulseTheta K.N p Q := by unfold pulseTheta;positivity
  apply (moment hs ht qp pp cp lo).trans
  calc
    _ ≤ C*p*Real.log K.N + 4/c^2*A*p*((1+Real.log (1+A))*Real.log K.N) := by
      refine add_le_add (pin.trans (le_mul_of_one_le_right (by positivity) k.le)) ?_
      have := Real.log_nonneg (show 1 ≤ 1+Q*K.T/p from
        le_add_of_nonneg_right (by positivity [K.hT]))
      gcongr
    _ = _ := by unfold cost;ring

end
end CoulombR12.Intercept
