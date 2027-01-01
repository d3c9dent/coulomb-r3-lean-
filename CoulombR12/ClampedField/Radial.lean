import CoulombR12.ClampedField.Regularity

/-! Primitive bounds with no restriction on the duration or the ratio Q t / p. -/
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

lemma inv_integrable (hp : 0 < p) (hq : 0 < Q) (ht : 0 ≤ t) (m : ℕ) :
    IntervalIntegrable (fun s => 1/(p+Q*s)^m) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  apply ContinuousOn.div (by fun_prop) ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow m)
  intro s hs
  have : 0 ≤ s := hs.1
  exact pow_ne_zero m (ne_of_gt (by positivity : 0 < p+Q*s))

lemma integrated_sq (hp : 0 < p) (hq : 0 < Q) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, 1/(p+Q*s)^2) ≤ 1/(p*Q) := by
  let f := fun s : ℝ => -(1/(p+Q*s))/Q
  have ff : ∀ s ∈ uIcc 0 t, HasDerivAt f (1/(p+Q*s)^2) s := by
    rw [uIcc_of_le ht]
    intro s hs
    have e : 0 < p+Q*s := by have := hs.1;positivity
    have d := (((hasDerivAt_id' s).const_mul Q).const_add p).inv e.ne'
    simp only [one_div,f]
    exact (d.neg.div_const Q).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ff (inv_integrable hp hq ht 2)]
  simp only [f,mul_zero,add_zero]
  have a : 0 ≤ 1/(p+Q*t)/Q := by positivity
  have b : 1/p/Q = 1/(p*Q) := by ring
  rw [neg_div,neg_div,b];linarith

lemma integrated_log (hp : 0 < p) (hq : 0 < Q) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, 1/(p+Q*s)^1) = Real.log (1+Q*t/p)/Q := by
  let f := fun s : ℝ => Real.log (p+Q*s)/Q
  have ff : ∀ s ∈ uIcc 0 t, HasDerivAt f (1/(p+Q*s)^1) s := by
    rw [uIcc_of_le ht]
    intro s hs
    have e : 0 < p+Q*s := by have := hs.1;positivity
    have d := (((hasDerivAt_id' s).const_mul Q).const_add p).log e.ne'
    exact (d.div_const Q).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ff (inv_integrable hp hq ht 1)]
  simp only [f,mul_zero,add_zero,←sub_div]
  rw [←Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne']

end
end CoulombR12.ClampedField
