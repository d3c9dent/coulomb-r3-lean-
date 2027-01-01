import CoulombR12.Convergence.Variation

/-! The unnormalized product comparison in the paper, with no factor from conditioning or normalization of the reference measure. -/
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

/-- This reference has total mass 1+η|D|. It is deliberately left
unnormalized throughout the block test. -/
def padded (B : IntervalBackground) (t R η : ℝ) (z : PhasePoint) :=
  B.f t z + pad R η z

def referenceMeasure (B : IntervalBackground) (t R η : ℝ) :=
  phaseDensity (padded B t R η)

lemma padded_m (B : IntervalBackground) (t R η : ℝ) : Measurable (padded B t R η) :=
  (B.hf_meas t).add (measurable_const.indicator (cell_m R))

theorem root (P : Density T) (ht : t ∈ Icc 0 T) (ep : 0 < η)
    (d : ‖w-z‖ ≤ u) :
    P.f t w ≤ (Real.sqrt (P.f t z) + slopeBound P*u)^2 ∧
    (Real.sqrt (P.f t z) + slopeBound P*u)^2 ≤
      (P.f t z+η)*(1+slopeBound P^2*u^2/η) := by
  constructor
  · exact (root_square P ht z w).trans (pow_le_pow_left₀
      (by positivity [slope_pos P])
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left d (slope_pos P).le)) _)
  simpa only [mul_pow] using amgm (P.nonneg t ht z) ep (slopeBound P*u)

theorem site (P : Density T) (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 B.T)
    (f : P.f t = B.f t) (ep : 0 < η) (s : ‖z‖ ≤ R) (d : ‖w-z‖ ≤ u) :
    B.f t w ≤ Real.exp ((slopeBound P^2/η)*u^2) * padded B t R η z := by
  obtain ⟨q,h⟩ := root P ht ep d
  rw [f] at q h
  rw [padded,pad_in s,mul_comm (Real.exp _)]
  apply (q.trans h).trans
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (B.hf_nonneg _ ht' _) ep.le)
  rw [add_comm,show slopeBound P^2*u^2/η = slopeBound P^2/η*u^2 by ring]
  exact Real.add_one_le_exp _

theorem product (G : FlowData b T) (P : Density T) (ht : t ∈ Icc 0 T)
    (f : P.f t = G.extended.f t) (np : 0 < (n:ℝ))
    (h : x ∈ event G.extended C c ε n) (u : C ≤ R) :
    productWeight (G.extended.f 0) x ≤
      ENNReal.ofReal (Real.exp (slopeBound P^2*(n*scale n ε))) *
      productWeight (padded G.extended t R (scale n ε)) (run x t) := by
  rw [←weight_run G np ht, recovered,reverse_run np ht.1]
  have ep := scale_pos np ε
  apply tensor_ratio (d:=fun i =>
    (slopeBound P^2/scale n ε)*Rates.error G.extended x i^2)
  · intro i
    exact site P ht ht f ep ((event_phase np h ht i).trans u) (event_pair np h ht i)
  have v := (div_le_iff₀ np).mp (event_strong np h)
  rw [←scale_sq np] at v
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left v (div_nonneg (sq_nonneg _) ep.le)).trans_eq ?_
  field_simp

end
end CoulombR12.VariationDetails
