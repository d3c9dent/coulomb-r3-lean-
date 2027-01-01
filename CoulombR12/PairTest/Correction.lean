import CoulombR12.PairTest.Chart

/-! The radial compensation and integration by parts for a moving pair selector. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}

/-- A linear velocity score is precisely the case admitting the
inverse-distance correction used in the introductory calculation. -/
theorem radial {q : ℝ → Pair} (v : HasDerivAt (fun s => (q s).1.1) (q t).1.2 t)
    (w : HasDerivAt (fun s => (q s).2.1) (q t).2.2 t)
    (m : gap (q t) ≠ 0) (b N : ℝ) :
    HasDerivAt (fun s => (b/N) * ‖gap (q s)‖⁻¹)
      (test (fun z => (-b) • z.2) (q t)/N) t := by
  have hn := norm_pos_iff.mpr m
  have d : HasDerivAt (fun s => gap (q s)) ((q t).1.2-(q t).2.2) t := v.sub w
  have e := d.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at e
  refine ((e.inv hn.ne').const_mul (b/N)).congr_deriv ?_
  simp only [test,diff,coulombK,real_inner_smul_left,← smul_sub,real_inner_smul_right]
  field_simp

/-- The derivative of the selector contributes a separate term. -/
theorem switching {f χ : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 t)
    (hc : AbsolutelyContinuousOnInterval χ 0 t) :
    (∫ s in (0:ℝ)..t, χ s * deriv f s) =
      χ t * f t - χ 0 * f 0 - ∫ s in (0:ℝ)..t, deriv χ s * f s :=
  hc.integral_mul_deriv_eq_deriv_mul hf

end
end CoulombR12.PairTest
