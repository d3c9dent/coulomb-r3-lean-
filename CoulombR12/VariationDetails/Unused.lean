import CoulombR12.VariationDetails.Trial

/-! Factor the unnormalized integral along the chosen disjoint blocks, retaining exactly n−km unused masses. -/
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

theorem count (e : Partition n k m) : k*m ≤ n := by
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm m] using
    (Fintype.card_le_of_injective e e.injective)

lemma log_m (e : Partition n k m) (a r : ℝ) (hA : MeasurableSet A) :
    Measurable (testSum e a r A) :=
  Finset.measurable_fun_sum _ fun j _ => (logTest_m a r hA).comp (block_m e j)

theorem exponential (e : Partition n k m) (ha : |a| ≤ 1) (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (A : Set (State k)) (x : State n) :
    ENNReal.ofReal (Real.exp (testSum e a r A x)) =
      ∏ j, ENNReal.ofReal (factor a r A (block e j x)) := by
  rw [testSum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun _ _ =>
    congrArg ENNReal.ofReal (Real.exp_log (trial_range h₀ h₁ ha A _).1)

theorem unused (e : Partition n k m) (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η)
    (ha : |a| ≤ 1) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (hA : MeasurableSet A) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (testSum e a r A x))
        ∂copies (referenceMeasure B t R η) n) =
      ENNReal.ofReal (normalizer R η) ^ (n-k*m) *
        (∫⁻ y, ENNReal.ofReal (factor a r A y) ∂copies (referenceMeasure B t R η) k) ^ m := by
  have := reference_prob ht R ep
  have np := (normalizer_pos R ep).le
  rw [scale_measure B t R ep n,scale_measure B t R ep k,lintegral_smul_measure,
    lintegral_smul_measure,smul_eq_mul,smul_eq_mul,ENNReal.ofReal_pow np,
    ENNReal.ofReal_pow np,lintegral_congr (exponential e ha h₀ h₁ A)]
  rw [test_product _ e (trial_m a r hA).ennreal_ofReal,mul_pow,←mul_assoc,
    ←pow_mul,←pow_add,Nat.sub_add_cancel (count e)]

end
end CoulombR12.VariationDetails
