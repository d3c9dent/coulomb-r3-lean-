import CoulombR3.Section4.InitialWindowExtension
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


lemma weighted_cap (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) (ap : 0 ≤ a) :
    (∫ t in Icc 0 T, (t+a)*P.D₀ t) ≤ slope I*(T^2/2+T*a) := by
  have h := bootstrap P tp hi tw
  have c : Continuous (fun t : ℝ => (t+a)*slope I) := by fun_prop
  refine (setIntegral_mono_on (weighted P tp a) (c.integrableOn_Icc) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (slope_bound ht hi (h _ ht))
      (add_nonneg ht.1 ap))).trans_eq ?_
  rw [integral_mul_const,integral_add (show Continuous (fun t : ℝ => t) from continuous_id).integrableOn_Icc
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),setIntegral_const,
    Real.volume_real_Icc_of_le tp,smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le tp,integral_id]
  ring

lemma unshifted_cap (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in Icc 0 T, t*P.D₀ t) ≤ 1/128 := by
  have e := weighted_cap P tp hi tw (a:=0) le_rfl
  simp only [add_zero,mul_zero] at e
  linarith [square tw tp]

lemma shifted_cap (P : ClassicalDensity T) (tp : 0 ≤ T)
    (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    (∫ t in Icc 0 T, (t+T)*P.D₀ t) ≤ 3/128 := by
  have e := weighted_cap P tp hi tw tp
  linarith [square tw tp]

end
end CoulombR3.Section4.InitialWindow
