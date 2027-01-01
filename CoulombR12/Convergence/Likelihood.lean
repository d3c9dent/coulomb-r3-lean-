import CoulombR12.Convergence.Exchange

/-! First-order Taylor bound with Lipschitz gradient. Comparison of conditional densities. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace CoulombR12.Marginal
open CoulombR3.Section4.Quadratic hiding empirical_flow_eq supports massConst const_nn ball_cost margin spacing spacing_pos enough lower factor factor_pos flow_lip flow_ae lift_assign labelDist labelSup label_le label_sq phase_sq label_mean lifted upperConst upperConst_pos observed rates empirical_rate high_rate
open CoulombR12.Quadratic
open CoulombR3.Section4.Averages hiding safe_ae global initialD D_ae partition chebyshev prefactor D_high
open CoulombR12.Averages
open CoulombR3.Section4.Energy hiding law twin kinF potF space prob space_prob twin_prob densityCap cap_nn space_le sub_le momentCap cap_one per_site moment density density_meas density_nn fibre_int spatial_density kinetic_continuum potential_continuum fieldPower field_eq work_bd work_int work_eq loss_int loss_eq_field origin law_flow duo twin_flow pair_apart loss_bound forceLoss forceLoss_m power_integrable pe_int particle_pos_deriv potential_path powerF potential_step refKin refPower power_m kin_m field_bound kin_law ref_int power_fibre power_int kinetic_path power_expected kin_expected kinetic_step conservation kinF_nn potF_nn kinF_cont potF_cont power_cont powerF_cont derivatives current current_int field_integral pair_pick link_moment link_l2 cov_le variance_links pot_l2 pot_var link_mean pot_expectation interval_mass fluct worst slope slope_eq slope_m slope_cont fluct_cont worst_m worst_nn ref_zero along fluct_path drift worst_le worst_sq fluct_zero slope_second fluctCap worst_second worst_high pot_high inside inside_ae ae_high inside_high transported mean_move errors errors_nn kinetic_rate bias combined energy_rate edge_mean kin_cap initial_major initialCap initial_moment across travel kinetic_integral phase_cap combinedError peak coeff coeff_pos combined_nn error_cap combined_cap region region_meas in_region combined_cont combined_bdd peak_meas peak_cap fail_limit Vanishes from_moment dominated_initial Limits threshold threshold_small peak_small peak_vanishes all_sizes Success success limits_high Bounds
open CoulombR12.Energy
open CoulombR3.Section4.Marginal hiding samples_preserve relabel_error relabel_label event event_m event_symm event_high decode event_safe event_inside event_phase event_strong event_label event_average event_pair exchange_samples conditioned conditioned_prob exchange_event reference ref_m recovered recovered_m weight_run density density_m samples_density conditioned_density d_lip taylor_along taylor slopeBound slope_sq slope_pos directional derivative_bound gradient_sq root_square root_lip regular referenceLaw density_total regular_m regular_nn reference_prob regular_tv exp_pad ratio price price_pos event_weight event_density likelihood distance distance_one constant constant_pos one_time TVRate tv_rate clip clip_c clip_eq states states_c excess excess_c residual_on residual_c time_residual time_error phase_error error_meas error_le restricted_exchange restricted_sum score selected good_scores characteristic characteristic_m pathLaw path_prob independent independent_law pathGap pathGap_m chosen_nonneg pathGap_sq path_bound PathConvergence bad_small path_limit target costAt actual_law ref_law target_law jointDist joint_bound site site_m site_cov cost_le_score site_bound siteCap site_mean cost_m good_cost initial_int bad_cost remainder initial_bound remainder_limit allowance allowance_small cost_bound JointConvergence joint_limit Fixed Conclusion from_rates

variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : FlowData a T} {P : Density T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}

section
variable (P : Density T) (ht : t ∈ Icc 0 T)

include ht

lemma d_lip (z w : PhasePoint) :
    ‖P.phaseD t z - P.phaseD t w‖ ≤ P.cf * ‖z-w‖ := P.phaseLip t ht z w

lemma taylor_along (z h : PhasePoint) (s : ℝ) (hs : 0 ≤ s) :
    P.phaseD t (z + s • h) h ≤ P.phaseD t z h + P.cf*‖h‖^2*s := by
  have u := d_lip P ht (z+s•h) z
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs] at u
  have b := ((P.phaseD t (z+s•h)-P.phaseD t z).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right u (norm_nonneg h))
  change ‖P.phaseD t (z+s•h) h - P.phaseD t z h‖ ≤ _ at b
  rw [Real.norm_eq_abs] at b
  linarith [(abs_le.mp b).2]

lemma taylor (z h : PhasePoint) :
    P.f t (z+h) ≤ P.f t z + P.phaseD t z h + (P.cf/2)*‖h‖^2 := by
  let l (s : ℝ) := z+s•h
  let g (s : ℝ) := P.phaseD t (l s) h
  have d (s : ℝ) : HasDerivAt (P.f t ∘ l) (g s) s := by
    have a : HasDerivAt l h s := by
      simpa only [one_smul,l] using ((hasDerivAt_id' s).smul_const h).const_add z
    exact (P.phaseDeriv t ht (l s)).comp_hasDerivAt s a
  have c : Continuous g := by
    have m : Continuous (P.phaseD t) := P.jetD.slice ht
    have r : Continuous l := by unfold l; fun_prop
    exact (m.comp r).clm_apply continuous_const
  have i := c.intervalIntegrable (μ:=volume) 0 1
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) i
  have u : IntervalIntegrable (fun s : ℝ => P.cf*‖h‖^2*s) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have b := intervalIntegral.integral_mono_on zero_le_one i
    ((intervalIntegrable_const (c:=P.phaseD t z h)).add u)
    (fun s hs => taylor_along P ht z h s hs.1)
  rw [e,intervalIntegral.integral_add intervalIntegrable_const u,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id] at b
  simp only [comp_apply,l,one_smul,zero_smul,add_zero,sub_zero,smul_eq_mul] at b
  linarith
end

section
def slopeBound (P : Density T) := Real.sqrt (P.cf/2)

lemma slope_sq (P : Density T) : slopeBound P ^ 2 = P.cf/2 :=
  Real.sq_sqrt (half_pos P.hcf).le

lemma slope_pos (P : Density T) : 0 < slopeBound P :=
  Real.sqrt_pos.2 (half_pos P.hcf)

variable (P : Density T) (ht : t ∈ Icc 0 T)

include ht

lemma directional (z h : PhasePoint) :
    (P.phaseD t z h)^2 ≤ 2*P.cf*P.f t z*‖h‖^2 := by
  by_cases h0 : h = 0
  · simp [h0]
  have a : 0 < ‖h‖ := norm_pos_iff.mpr h0
  have c := P.hcf
  let v := -(P.phaseD t z h)/(P.cf*‖h‖^2)
  have u := (P.nonneg t ht _).trans (taylor P ht z (v•h))
  rw [map_smul,smul_eq_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at u
  unfold v at u
  field_simp at u
  linarith

lemma derivative_bound (z : PhasePoint) :
    ‖P.phaseD t z‖ ≤ 2*slopeBound P*Real.sqrt (P.f t z) := by
  have s := slope_pos P
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,slope_sq,Real.sq_sqrt (P.nonneg _ ht _)]
  exact (directional P ht z h).trans_eq (by ring)

lemma gradient_sq (z : PhasePoint) : ‖P.phaseD t z‖^2 ≤ 2*P.cf*P.f t z := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (derivative_bound P ht z) 2).trans_eq
  rw [mul_pow,mul_pow,slope_sq,Real.sq_sqrt (P.nonneg _ ht _)]
  ring

lemma root_square (z w : PhasePoint) :
    P.f t w ≤ (Real.sqrt (P.f t z) + slopeBound P*‖w-z‖)^2 := by
  have d := ((P.phaseD t z).le_opNorm (w-z)).trans
    (mul_le_mul_of_nonneg_right (derivative_bound P ht z) (norm_nonneg _))
  rw [Real.norm_eq_abs] at d
  have a := taylor P ht z (w-z)
  rw [add_sub_cancel] at a
  rw [add_sq,Real.sq_sqrt (P.nonneg _ ht _),mul_pow,slope_sq]
  linarith [(abs_le.mp d).2]

lemma root_lip (z w : PhasePoint) :
    |Real.sqrt (P.f t w)-Real.sqrt (P.f t z)| ≤ slopeBound P * ‖w-z‖ := by
  have s := slope_pos P
  have b (z w) := Real.sqrt_le_iff.mpr
    (And.intro (by positivity) (root_square P ht z w))
  rw [abs_sub_le_iff]
  exact ⟨by linarith [b z w],by have e := b w z;rw [norm_sub_rev] at e;linarith⟩
end

def regular (B : IntervalBackground) (t R η : ℝ) (z : PhasePoint) :=
  (B.f t z + pad R η z) / normalizer R η

def referenceLaw (B : IntervalBackground) (t R η : ℝ) := phaseDensity (regular B t R η)

lemma density_total (ht : t ∈ Icc 0 B.T) :
    Integrable (B.f t) ∧ (∫ z, B.f t z) = 1 := by
  have a := (B.hf_prob t ht).measure_univ
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at a
  have m := (B.hf_meas t).ennreal_ofReal.aemeasurable (μ:=volume)
  have i := integrable_toReal_of_lintegral_ne_top m (a ▸ ENNReal.one_ne_top)
  have b := integral_toReal m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [a,ENNReal.toReal_one] at b
  simp only [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _)] at i b
  exact ⟨i,b⟩

lemma regular_m (B : IntervalBackground) (t R η : ℝ) : Measurable (regular B t R η) :=
  ((B.hf_meas t).add (measurable_const.indicator (cell_m R))).div_const _

lemma regular_nn (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (z : PhasePoint) :
    0 ≤ regular B t R η z :=
  div_nonneg (add_nonneg (B.hf_nonneg t ht z) (pad_nn R ep z)) (normalizer_pos _ ep).le

lemma reference_prob (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) :
    IsProbabilityMeasure (referenceLaw B t R η) := by
  obtain ⟨i,b⟩ := density_total ht
  have a : Integrable (regular B t R η) := (i.add (pad_int R η)).div_const _
  constructor
  rw [referenceLaw,phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall (regular_nn ht R ep)),
    ENNReal.ofReal_eq_one]
  unfold regular
  rw [integral_div,integral_add i (pad_int R η),b,pad_integral]
  exact div_self (normalizer_pos R ep).ne'

theorem regular_tv (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (k : ℕ) :
    tv (copies (referenceLaw B t R η) k) (copies (law B t) k) ≤ min 1 (k*η*size R) := by
  have := Energy.prob ht
  have h := reference_prob ht R ep
  have r : IsProbabilityMeasure (phaseDensity (regular B t R η)) := h
  refine le_min (tv_one _ _) ?_
  rw [tv_swap,mul_assoc]
  have v := normalizer_pos R ep
  apply le_trans _ (inverse_charge (mul_nonneg ep (size_nn R)) k)
  apply tv_lower
  · intro A m
    apply product_minor (B.hf_meas t) (regular_m B t R η) (inv_nonneg.mpr v.le) _ m
    intro z
    rw [regular,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pad_nn R ep z)) (by positivity)
  exact pow_le_one₀ (inv_nonneg.mpr v.le) (inv_le_one_of_one_le₀ (normalizer_one R ep))

lemma exp_pad (B : IntervalBackground) (ht : t ∈ Icc 0 B.T)
    (ep : 0 < η) (b : ‖z‖ ≤ R) (u : ℝ) :
    (B.f t z+η)*(1+u^2/η) ≤
    Real.exp (η*size R + u^2/η) * regular B t R η z := by
  have f := regular_nn ht R ep.le z
  have a : normalizer R η ≤ Real.exp (η*size R) := by
    unfold normalizer
    rw [add_comm]
    exact Real.add_one_le_exp _
  have b₁ : 1+u^2/η ≤ Real.exp (u^2/η) := by rw [add_comm]; exact Real.add_one_le_exp _
  have r : normalizer R η * regular B t R η z = B.f t z + η := by
    rw [regular,pad_in b,mul_div_cancel₀ _ (normalizer_pos R ep.le).ne']
  rw [Real.exp_add,←r,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul a b₁ (by positivity) (Real.exp_pos _).le) f

lemma ratio (P : Density T) (ht : t ∈ Icc 0 T)
    (ht' : t ∈ Icc 0 B.T) (f : P.f t = B.f t) (ep : 0 < η) (b : ‖z‖ ≤ R)
    (h : ‖w-z‖ ≤ d) :
    B.f t w ≤ Real.exp (η*size R + (slopeBound P^2/η)*d^2) * regular B t R η z := by
  have s := slope_pos P
  have a := root_square P ht z w
  rw [f] at a
  apply a.trans
  apply (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h s.le)) 2).trans
  apply (amgm (B.hf_nonneg _ ht' z) ep (slopeBound P*d)).trans
  rw [show slopeBound P^2/η*d^2 = (slopeBound P*d)^2/η by ring]
  exact exp_pad B ht' ep b _

def price (P : Density T) (R : ℝ) :=
  1 + (size R + slopeBound P^2)

lemma price_pos (P : Density T) (R : ℝ) : 0 < price P R :=
  add_pos_of_pos_of_nonneg one_pos (add_nonneg (size_nn R) (sq_nonneg _))

lemma event_weight (G : FlowData a T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 0 < (n:ℝ)) (h : x ∈ event G.extended C c ε n) (u : C ≤ R) :
    productWeight (G.extended.f 0) x ≤
      ENNReal.ofReal (Real.exp ((size R + slopeBound P^2)*(n*scale n ε))) *
      productWeight (regular G.extended t R (scale n ε)) (run x t) := by
  rw [←weight_run G np ht, recovered,reverse_run np ht.1]
  apply tensor_ratio (d:=fun i => cost R (slopeBound P) (scale n ε) (Rates.error G.extended x i))
  · intro i
    exact ratio P ht ht f (scale_pos np ε) ((event_phase np h ht i).trans u) (event_pair np h ht i)
  exact cost_sum np (scale_pos np ε) (by rw [scale_sq np];exact event_strong np h) _ _

lemma event_density (G : FlowData a T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 1 ≤ (n:ℝ)) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n))
    (hy : y ∈ forward t (event G.extended C c ε n)) :
    density G.extended (event G.extended C c ε n) t y ≤
      ENNReal.ofReal (Real.exp (price P R*(n*scale n ε))) *
        productWeight (regular G.extended t R (scale n ε)) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have p := zero_lt_one.trans_le np
  rw [density,weight_run G p ht,price,add_mul,one_mul,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  exact mul_le_mul' (half_charge b (many_scale np ep)) (event_weight G P ht f p hx u)

theorem likelihood (G : FlowData a T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 1 ≤ (n:ℝ)) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n)) :
    conditioned G.extended (event G.extended C c ε n) t ≤
      ENNReal.ofReal (Real.exp (price P R * (n*scale n ε))) •
        copies (referenceLaw G.extended t R (scale n ε)) n := by
  have h := zero_lt_one.trans_le np
  have m := event_m G.extended C c ε n
  rw [conditioned_density G h ht event_safe m, referenceLaw,product_density (regular_m ..)]
  exact compare_density _ (run_image h ht.1 event_safe m)
    (fun _ hy => event_density G P ht f np ep u b hy)

end CoulombR12.Marginal
end
