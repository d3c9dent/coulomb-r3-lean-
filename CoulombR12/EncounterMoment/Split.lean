import CoulombR3.Section2.Outreach

/-! Quadratic observables of the pulse measure, with both factors evaluated at t₊. No continuation beyond the physical prefix is assumed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EncounterMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {k : ℕ} {P : TestGroup k} {i j : Fin k}
  {s b a T A r q C N d L : ℝ}
set_option synthInstance.maxSize 8192

lemma negative (bp : 0 < b) (in₀ : 0 ≤ A) (g : ℝ → ℝ) :
    (∫⁻ t, ENNReal.ofReal ((g (max t 0))^2) ∂(ENNReal.ofReal (A/b) •
      volume.restrict (Icc (-b) 0))) = ENNReal.ofReal (A*(g 0)^2) := by
  have e : (∫⁻ t in Icc (-b) (0:ℝ), ENNReal.ofReal ((g (max t 0))^2)) =
      ∫⁻ _t in Icc (-b) (0:ℝ), ENNReal.ofReal ((g 0)^2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [max_eq_right h.2]
  rw [lintegral_smul_measure,smul_eq_mul,e,setLIntegral_const,Real.volume_Icc,sub_neg_eq_add,zero_add,
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma positive (hs : 0 ≤ s) {f g : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 s))
    (cg : ContinuousOn g (Icc 0 s)) (fn : ∀ t ∈ Icc 0 s, 0 ≤ f t) :
    (∫⁻ t, ENNReal.ofReal ((g (max t 0))^2) ∂(volume.restrict (Ioc 0 s)).withDensity
      (fun t => ENNReal.ofReal (f t))) =
      ENNReal.ofReal (∫ t in Icc 0 s, f t * (g t)^2) := by
  let ν := volume.restrict (Ioc (0:ℝ) s)
  have cd := cg.pow 2
  have mf : AEMeasurable (fun t => ENNReal.ofReal (f t)) ν :=
    ((cf.intervalIntegrable_of_Icc (μ:=volume) hs).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have mg : AEMeasurable (fun t => ENNReal.ofReal ((g (max t 0))^2)) ν := by
    refine ((cd.intervalIntegrable_of_Icc (μ:=volume) hs).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [max_eq_left h.1.le,Pi.pow_apply]
  have mx : Integrable (fun t => f t * (g t)^2) ν := ((cf.mul cd).intervalIntegrable_of_Icc hs).1
  have nx : 0 ≤ᵐ[ν] fun t => f t * (g t)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (fn _ (Ioc_subset_Icc_self h)) (sq_nonneg _)
  rw [lintegral_withDensity_eq_lintegral_mul₀ mf mg,integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal mx nx]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  simp only [Pi.mul_apply,max_eq_left h.1.le,ENNReal.ofReal_mul (fn t (Ioc_subset_Icc_self h))]

theorem split (hs : 0 ≤ s) (bp : 0 < b) (in₀ : 0 ≤ A) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 s)) (cg : ContinuousOn g (Icc 0 s)) (fn : ∀ t ∈ Icc 0 s, 0 ≤ f t) :
    (∫⁻ t, ENNReal.ofReal ((g (max t 0))^2) ∂pulseTimeMeasure s b A f) =
      ENNReal.ofReal (A*(g 0)^2 + ∫ t in Icc 0 s, f t * (g t)^2) := by
  have n : 0 ≤ ∫ t in Icc 0 s, f t * (g t)^2 := setIntegral_nonneg measurableSet_Icc
    (fun t h => mul_nonneg (fn _ h) (sq_nonneg _))
  rw [pulseTimeMeasure,lintegral_add_measure,negative bp in₀,positive hs cf cg fn,
    ENNReal.ofReal_add (by positivity) n]

end
end CoulombR12.EncounterMoment
