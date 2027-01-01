import CoulombR12.VariationDetails.Lower

/-! Solve the quadratic for all particle numbers and take the supremum over Borel tests. No lower bound on the event probability is needed. -/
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

lemma logarithm (u : 0 ≤ K) :
    Real.log (1+Real.exp K) ≤ 1+K := by
  rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
  have a : 1 ≤ Real.exp K := Real.one_le_exp_iff.mpr u
  have b := Real.add_one_le_exp 1
  nlinarith [mul_le_mul_of_nonneg_right b (Real.exp_pos K).le]

theorem solve (kp : 0 < k) (kn : k ≤ n) (ep : 0 ≤ η) (hi : 1 ≤ n*η)
    (cp : 0 ≤ C) (bp : 0 ≤ b) (q :
      (↑(n/k:ℕ):ℝ)*a^2/4 ≤ Real.log (1+Real.exp (C*(n*η))) +
        (↑(n/k:ℕ):ℝ)*|a|/2*b) :
    |a| ≤ 2*b + Real.sqrt (8*(1+C))*Real.sqrt (k*η) := by
  let m := (↑(n/k:ℕ):ℝ)
  have mp : 0 < m := by unfold m; exact_mod_cast Nat.div_pos kn kp
  have h : Real.log (1+Real.exp (C*(n*η))) ≤ (1+C)*(2*k*m*η) := by
    apply (logarithm (by positivity)).trans
    refine le_trans (b:=(1+C)*(n*η)) (by nlinarith) ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (block_count kp kn) ep) (by positivity)
  have d : |a|^2-2*|a| * b ≤ 8*(1+C)*(k*η) := by
    apply le_of_mul_le_mul_left _ mp
    rw [sq_abs]
    change m*a^2/4 ≤ _ + m*|a|/2*b at q
    linarith only [q,h]
  have r := Real.sq_sqrt (show 0 ≤ 8*(1+C) by positivity)
  have s := Real.sq_sqrt (show 0 ≤ (k:ℝ)*η by positivity)
  by_contra! u
  have v : 0 < |a| - 2*b := by linarith [show 0 ≤ Real.sqrt (8*(1+C))*Real.sqrt (k*η) by positivity]
  have w : (Real.sqrt (8*(1+C))*Real.sqrt (k*η))^2 < (|a| - 2*b)^2 :=
    pow_lt_pow_left₀ (by linarith only [u]) (by positivity) (by norm_num)
  rw [mul_pow,r,s] at w
  nlinarith [mul_nonneg bp v.le]

theorem direct (G : FlowData b T) (P : Density T) (ht : t ∈ Icc 0 T)
    (f : P.f t = G.extended.f t) (kp : 0 < k) (kn : k ≤ n) (ep : 0 < ε)
    (u : C ≤ R) (c : ℝ) :
    distance G.extended kn t ≤
      2*(samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ +
      Real.sqrt (8*(1+exponent P R))*Real.sqrt (k*scale n ε) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast kp.trans_le kn
  have p := zero_lt_one.trans_le np
  have cp : 0 ≤ exponent P R := by unfold exponent; positivity [size_nn R]
  apply tv_le
  intro A hA
  exact solve kp kn (scale_pos p ε).le (many_scale np ep) cp measureReal_nonneg
    (quadratic (partition n k) kn G P ht f p u c ε hA rfl rfl)

end
end CoulombR12.VariationDetails
