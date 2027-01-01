import CoulombR3.Section2.Terminal

/-! Logarithmic derivative of the upper branch, with x = log j. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} {s : Finset V} {a b c : V} {t : V → ℝ}

open Real

def profile (L K j : ℝ) : ℝ := L*(1/20+rankXi*log (j/K))

theorem profile_at (L δ : ℝ) (K j : ℕ) (hK : 1 ≤ K) (hj : K ≤ j) :
    profile L K j = -L*rankThreshold K δ j := by
  rw [profile,rankThreshold_eq_top K hK δ j hj]
  ring

theorem derivative {L K j : ℝ} (hL : 0 < L) (hK : 0 < K) (hj : K ≤ j) :
    let u := rankXi/(1/20+rankXi*log (j/K))
    HasDerivAt (fun x => log (profile L K (exp x))) u (log j) ∧ u < 1/3 := by
  have jp := hK.trans_le hj
  have ln := log_nonneg ((one_le_div hK).mpr hj)
  have xi : 0 < rankXi := by norm_num [rankXi]
  have w : 0 < 1/20 + rankXi * log (j/K) := by positivity
  have r : (fun x => log (profile L K (exp x))) =
      fun x => log (L*(1/20+rankXi*(x-log K))) := by
    funext x
    rw [profile,log_div (exp_pos _).ne' hK.ne',log_exp]
  intro u
  constructor
  · rw [r]
    have a : HasDerivAt (fun x => L*(1/20+rankXi*(x-log K))) (L*(rankXi*1)) (log j) :=
      ((((hasDerivAt_id' (log j)).sub_const (log K)).const_mul rankXi).const_add _).const_mul L
    rw [log_div jp.ne' hK.ne'] at w
    have b := a.log (mul_pos hL w).ne'
    unfold u
    rw [log_div jp.ne' hK.ne']
    simpa only [mul_one,mul_div_mul_left _ _ hL.ne'] using b
  · unfold u
    rw [div_lt_iff₀ w]
    have a : rankXi < 1/60 := by norm_num [rankXi]
    linarith [mul_nonneg xi.le ln]

end
end CoulombR12.StampDetails
