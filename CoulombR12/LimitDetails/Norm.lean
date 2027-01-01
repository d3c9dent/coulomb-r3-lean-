import CoulombR12.Convergence.Moments
import CoulombR12.KernelDetails.Minkowski

/-! Write the time-integrated second-moment estimate using the actual L² seminorm, including its measurability hypotheses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LimitDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Quadratic (assign confined assign_l2)
open CoulombR3.Section4.Averages (copies sample_ae expected_cell deviation_int cut)
open CoulombR3.Section4.Matching (dyadic scale deviation)
open scoped RealInnerProductSpace Interval
variable {n j : ℕ} {a T R C p : ℝ} {G : FlowData a T} {B : IntervalBackground}
    {ρ : Measure PhasePoint}
set_option linter.unusedSectionVars false

open CoulombR3.Section4.Energy (Second)
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → ℝ}

lemma l2 (m : Measurable f) (μ : Measure X) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal |f x| ^ 2 ∂μ)^(1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    m.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs]

lemma second (m : Measurable f) (h : Second μ f C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have d : 0 ≤ (∫ x, f x ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have n := d.trans h.2
  rw [l2 m,Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg n (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h.2)
  rw [ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_mono
  intro x
  simp only [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,le_refl]

lemma rate (m : Measurable f) (h : Second μ f (C^2/n)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (|C|/Real.sqrt n) := by
  simpa only [Real.sqrt_div (sq_nonneg C),Real.sqrt_sq_eq_abs] using second m h

/-- Minkowski for the integral of the absolute derivative. All integrals
are over the same product law. -/
theorem time [SFinite μ] [SFinite ν] (g : Y → X → ℝ) (m : Measurable (uncurry g))
    (i : ∀ x, Integrable (fun t => |g t x|) ν) :
    eLpNorm (fun x => ∫ t, |g t x| ∂ν) 2 μ ≤ ∫⁻ t, eLpNorm (g t) 2 μ ∂ν := by
  have b : Measurable (fun z : X × Y => |g z.2 z.1|) := (m.comp measurable_swap).abs
  have z : Measurable (fun x => ∫ t, |g t x| ∂ν) :=
    b.stronglyMeasurable.integral_prod_right'.measurable
  let k (x : X) (t : Y) := ENNReal.ofReal |g t x|
  have eq (x) : ENNReal.ofReal |∫ t, |g t x| ∂ν| = ∫⁻ t, k x t ∂ν := by
    rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact ofReal_integral_eq_lintegral_ofReal (i x) (Eventually.of_forall fun _ => abs_nonneg _)
  rw [l2 z]
  simp_rw [eq]
  refine (ENNReal.rpow_le_rpow (KernelDetails.minkowski μ ν k b.ennreal_ofReal)
    (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq ?_
  rw [← ENNReal.rpow_natCast_mul,show (↑(2:ℕ) * (1/2):ℝ) = 1 by norm_num,ENNReal.rpow_one]
  exact lintegral_congr fun t => (l2 (show Measurable (g t) from m.of_uncurry_left) μ).symm

end
end CoulombR12.LimitDetails
