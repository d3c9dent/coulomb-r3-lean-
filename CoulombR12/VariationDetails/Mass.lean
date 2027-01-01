import CoulombR12.VariationDetails.Image

/-! The full mass of every padded product and domination of the independent background. -/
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

theorem scale_measure (B : IntervalBackground) (t R : ℝ) (ep : 0 ≤ η) (k : ℕ) :
    copies (referenceMeasure B t R η) k =
      ENNReal.ofReal (normalizer R η ^ k) • copies (referenceLaw B t R η) k := by
  have np := normalizer_pos R ep
  rw [referenceMeasure,referenceLaw,product_density (padded_m ..),product_density (regular_m ..)]
  ext U mU
  rw [smul_apply,withDensity_apply _ mU,withDensity_apply _ mU,smul_eq_mul,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  have h (z : PhasePoint) : padded B t R η z = normalizer R η * regular B t R η z := by
    rw [regular,mul_div_cancel₀ _ np.ne']
    rfl
  simp only [productWeight,h,ENNReal.ofReal_mul np.le,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow np.le]

theorem mass (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (k : ℕ) :
    copies (referenceMeasure B t R η) k univ = ENNReal.ofReal (normalizer R η ^ k) := by
  have := reference_prob ht R ep
  rw [scale_measure B t R ep,smul_apply,measure_univ,smul_eq_mul,mul_one]

theorem dominates (B : IntervalBackground) (t R : ℝ) (ep : 0 ≤ η) (k : ℕ) :
    copies (Energy.law B t) k ≤ copies (referenceMeasure B t R η) k := by
  rw [Energy.law,referenceMeasure,product_density (B.hf_meas t),product_density (padded_m ..)]
  refine Measure.le_iff.mpr fun U mU => ?_
  rw [withDensity_apply _ mU,withDensity_apply _ mU]
  refine lintegral_mono fun y => Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_
  exact le_add_of_nonneg_right (pad_nn R ep _)

end
end CoulombR12.VariationDetails
