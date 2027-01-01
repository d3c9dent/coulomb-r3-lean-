import CoulombR12.VariationDetails.Unused

/-! Charge the padded product at most twice per coordinate and integrate the block test over the original good event. -/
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

theorem room (e : Partition n k m) (R : ℝ) (ep : 0 ≤ η) :
    normalizer R η ^ (n-k*m+2*k*m) ≤ Real.exp (2*size R*(n*η)) := by
  have h := count e
  have b : n-k*m+2*k*m ≤ 2*n := by rw [mul_assoc]; omega
  have l : normalizer R η ≤ Real.exp (η*size R) := by
    rw [normalizer,add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_right₀ (normalizer_one R ep) b).trans ?_
  refine (pow_le_pow_left₀ (normalizer_pos R ep).le l _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  push_cast
  ring_nf

theorem whole (e : Partition n k m) (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η)
    (ha : |a| ≤ 1) (hA : MeasurableSet A) (hr : r = (copies (Energy.law B t) k).real A) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (testSum e a r A x))
        ∂copies (referenceMeasure B t R η) n) ≤ ENNReal.ofReal (Real.exp (2*size R*(n*η))) := by
  have := Energy.prob ht
  subst r
  have h := block_integral ht R ep ha hA rfl
  have b := h.1.trans (ENNReal.ofReal_le_ofReal h.2)
  rw [unused e ht R ep ha measureReal_nonneg measureReal_le_one hA]
  apply (mul_le_mul_right (pow_le_pow_left' b m) _).trans
  rw [ENNReal.ofReal_pow (normalizer_pos R ep).le,←pow_mul,←pow_add,
    ←ENNReal.ofReal_pow (normalizer_pos R ep).le]
  exact ENNReal.ofReal_le_ofReal (room e R ep)

def exponent (P : Density T) (R : ℝ) := slopeBound P^2 + 2*size R

theorem good (e : Partition n k m) (G : FlowData b T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t) (np : 0 < (n:ℝ))
    (u : C ≤ R) (c ε : ℝ) (ha : |a| ≤ 1) (hA : MeasurableSet A)
    (hr : r = (copies (Energy.law G.extended t) k).real A) :
    (∫⁻ x in event G.extended C c ε n, ENNReal.ofReal (Real.exp (testSum e a r A (run x t)))
        ∂samples G.extended (Fin n)) ≤ ENNReal.ofReal (Real.exp (exponent P R*(n*scale n ε))) := by
  have h := test G P ht f np u c ε _ (log_m e a r hA).exp.ennreal_ofReal
  refine h.trans ((mul_le_mul_right (whole e ht R (scale_pos np ε).le ha hA hr) _).trans_eq ?_)
  rw [exponent,add_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

end
end CoulombR12.VariationDetails
