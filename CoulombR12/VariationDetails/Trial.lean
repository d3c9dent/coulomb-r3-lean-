import CoulombR12.VariationDetails.Mass

/-! The single block bound follows by integrating against the positive excess measure. -/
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

abbrev factor (a r : ℝ) (A : Set (State k)) :=
  CoulombR3.Section4.Marginal.trial a r A

theorem half [IsProbabilityMeasure M] (ha : |a| ≤ 1) (D : Set (State n)) (x : State n) :
    1/2 ≤ factor a (M.real D) D x ∧ factor a (M.real D) D x ≤ 3/2 := by
  have h := abs_le.mp (half_tick (r:=M.real D) measureReal_nonneg measureReal_le_one ha D x)
  unfold factor CoulombR3.Section4.Marginal.trial
  constructor <;> linarith

theorem excess_mass {N : Measure (State k)} [IsProbabilityMeasure N]
    {U : Measure (State k)} (le : N ≤ U) (tot : U univ = ENNReal.ofReal u) (h : 1 ≤ u)
    (ha : |a| ≤ 1) (hA : MeasurableSet A) :
    (∫⁻ y, ENNReal.ofReal (factor a (N.real A) A y) ∂U) ≤
      ENNReal.ofReal (1+3/2*(u-1)) := by
  let F := fun y => ENNReal.ofReal (factor a (N.real A) A y)
  have p : (∫⁻ y, F y ∂U) = (∫⁻ y, F y ∂(U-N)) + (∫⁻ y, F y ∂N) := by
    rw [←lintegral_add_measure,Measure.sub_add_cancel_of_le le]
  have q : (∫⁻ y, F y ∂(U-N)) ≤ ENNReal.ofReal (3/2) * (U-N) univ := by
    rw [←lintegral_const]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (half (M:=N) ha A y).2
  rw [Measure.sub_apply MeasurableSet.univ le,tot,measure_univ] at q
  have j : (∫⁻ y, F y ∂N) = 1 := trial_unit ha hA
  rw [p,j,ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr h)),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sub _ zero_le_one,ENNReal.ofReal_one,
    add_comm 1]
  exact add_le_add_left q _

theorem block_integral (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (ha : |a| ≤ 1)
    (hA : MeasurableSet A) (hr : r = (copies (Energy.law B t) k).real A) :
    (∫⁻ y, ENNReal.ofReal (factor a r A y) ∂copies (referenceMeasure B t R η) k) ≤
      ENNReal.ofReal (1+3/2*(normalizer R η ^ k-1)) ∧
    1+3/2*(normalizer R η ^ k-1) ≤ normalizer R η ^ (2*k) := by
  have := Energy.prob ht
  subst r
  have h := one_le_pow₀ (normalizer_one R ep) (n:=k)
  refine ⟨excess_mass (dominates B t R ep k) (mass ht R ep k) h ha hA,?_⟩
  rw [mul_comm 2, pow_mul]
  nlinarith [sq_nonneg (normalizer R η ^ k-1)]

end
end CoulombR12.VariationDetails
