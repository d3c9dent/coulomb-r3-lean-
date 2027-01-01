import CoulombR12.VariationDetails.Solve

/-! Use the symmetric event supplied by the rates theorem for every n and every admissible marginal size. -/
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

/-- The direct estimate gives precisely the uniform TV statement, with
the bad event measured under the original, unconditioned law. -/
theorem uniform (G : FlowData b T) (P : Density T)
    (f : P.f = G.f) (ep : 0 < ε) (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ TVRate G.extended ε L d := by
  obtain ⟨D,d,bp,dp,hp⟩ := Energy.all_sizes (event_high h)
  let R := max C G.extended.C0
  let L := max (2*D) (Real.sqrt (8*(1+exponent P R)))
  refine ⟨L,d,lt_of_lt_of_le (by positivity : 0 < 2*D) (le_max_left ..),dp,?_⟩
  intro n k kp kn t ht
  have np := kp.trans_le kn
  have g : 1-D*(n:ℝ)^(-d) ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n) :=
    (hp n np).trans (measureReal_mono (fun _ hy => High.valid hy))
  have b : (samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ ≤ D*(n:ℝ)^(-d) := by
    rw [probReal_compl_eq_one_sub (event_m ..)]
    linarith
  have a : P.f t = G.extended.f t := (congrFun f t).trans (G.f_eq ht).symm
  have v := direct G P ht a kp kn ep (le_max_left C G.extended.C0) c
  rw [show -(1/2:ℝ)+ε/2 = CoulombR3.Section4.Energy.expo ε by unfold CoulombR3.Section4.Energy.expo; ring]
  refine v.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))
  apply (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

end
end CoulombR12.VariationDetails
