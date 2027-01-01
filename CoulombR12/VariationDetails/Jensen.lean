import CoulombR12.VariationDetails.Whole

/-! Jensen on the original sample, including zero-probability good events, and the sharp complement loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VariationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Averages (copies)
open CoulombR3.Section4.Marginal hiding samples_preserve relabel_error relabel_label event event_m event_symm event_high decode event_safe event_inside event_phase event_strong event_label event_average event_pair exchange_samples conditioned conditioned_prob exchange_event reference ref_m recovered recovered_m weight_run density density_m samples_density conditioned_density d_lip taylor_along taylor slopeBound slope_sq slope_pos directional derivative_bound gradient_sq root_square root_lip regular referenceLaw density_total regular_m regular_nn reference_prob regular_tv exp_pad ratio price price_pos event_weight event_density likelihood distance distance_one constant constant_pos one_time TVRate tv_rate clip clip_c clip_eq states states_c excess excess_c residual_on residual_c time_residual time_error phase_error error_meas error_le restricted_exchange restricted_sum score selected good_scores characteristic characteristic_m pathLaw path_prob independent independent_law pathGap pathGap_m chosen_nonneg pathGap_sq path_bound PathConvergence bad_small path_limit target costAt actual_law ref_law target_law jointDist joint_bound site site_m site_cov cost_le_score site_bound siteCap site_mean cost_m good_cost initial_int bad_cost remainder initial_bound remainder_limit allowance allowance_small cost_bound JointConvergence joint_limit Fixed Conclusion from_rates
open CoulombR12.Marginal
set_option linter.unusedSectionVars false
variable {n k m : ℕ} {b T t c C R ε η a r u L K : ℝ}
    {B : IntervalBackground} {G : FlowData b T} {P : Density T}
    {x y : State n} {z w : PhasePoint} {E : Set (State n)} {A : Set (State k)}
    {ρ ν : Measure PhasePoint} {M : Measure (State n)}

/-- Use the unconditioned law. The test equals one on the complement
after the logarithm has been multiplied by the indicator. -/
theorem jensen [IsProbabilityMeasure M] {F : State n → ℝ} (mE : MeasurableSet E)
    (i : Integrable F M) (on_bad : ∀ x ∈ Eᶜ, F x ≤ L)
    (on_good : (∫⁻ x in E, ENNReal.ofReal (Real.exp (F x)) ∂M) ≤ ENNReal.ofReal (Real.exp K)) :
    (∫ x, F x ∂M) ≤ Real.log (1+Real.exp K) + L*M.real Eᶜ := by
  have j : (∫⁻ x, ENNReal.ofReal (Real.exp (E.indicator F x)) ∂M) ≤
      ENNReal.ofReal (Real.exp (Real.log (1+Real.exp K))) := by
    rw [Real.exp_log (by positivity),ENNReal.ofReal_add zero_le_one (Real.exp_pos K).le,
      ENNReal.ofReal_one]
    let g := fun x => ENNReal.ofReal (Real.exp (F x))
    refine le_trans (b:=∫⁻ x, 1 + E.indicator g x ∂M) (lintegral_mono fun x => ?_) ?_
    · by_cases h : x ∈ E
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact le_add_self
      rw [indicator_of_notMem h,indicator_of_notMem h,Real.exp_zero,ENNReal.ofReal_one,add_zero]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_indicator mE]
    exact add_le_add le_rfl on_good
  have h := exp_jensen (i.indicator mE) j
  rw [integral_indicator mE] at h
  rw [← integral_add_compl mE i]
  refine add_le_add h ?_
  have u : (∫ x in Eᶜ, F x ∂M) ≤ ∫ _ in Eᶜ, L ∂M :=
    integral_mono_ae i.integrableOn (integrable_const _) ((ae_restrict_mem mE.compl).mono on_bad)
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at u

theorem bad (e : Partition n k m) (ha : |a| ≤ 1) (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (A : Set (State k)) (x : State n) :
    testSum e a r A x ≤ m*|a|/2 := by
  have b (y : State k) : logTest a r A y ≤ |a|/2 := by
    refine (Real.log_le_sub_one_of_pos (trial_range h₀ h₁ ha A y).1).trans ?_
    rw [CoulombR3.Section4.Marginal.trial,add_sub_cancel_left]
    exact (le_abs_self _).trans (tick_abs h₀ h₁ a A y)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => b (block e j x)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc]

end
end CoulombR12.VariationDetails
