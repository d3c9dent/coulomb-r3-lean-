import CoulombR12.Convergence.Likelihood

/-! Total variation for a growing number of labels and the exchangeable error budget. -/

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

def distance (B : IntervalBackground) (kn : k ≤ n) (t : ℝ) :=
  tv (trueLaw (law B 0) kn t) (copies (law B t) k)

lemma distance_one (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T) :
    distance B kn t ≤ 1 := by
  have := Energy.prob (origin B)
  have := Energy.prob ht
  have := prob_true (law B 0) np kn ht.1
  exact tv_one _ _

def constant (P : Density T) (R : ℝ) :=
  Real.sqrt (8*price P R) + (1+size R)

lemma constant_pos (P : Density T) (R : ℝ) :
    0 < constant P R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (add_pos_of_pos_of_nonneg one_pos (size_nn R))

lemma one_time (G : FlowData a T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (kp : 0 < k) (kn : k ≤ n) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n)) :
    distance G.extended kn t ≤
      (samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ +
        constant P R * Real.sqrt (k*scale n ε) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast kp.trans_le kn
  have r := zero_lt_one.trans_le np
  let B := G.extended
  have u₀ := scale_pos r ε
  have v := event_m B C c ε n
  have h := half_pos_measure b
  have := Energy.prob (B:=B) ht
  have := reference_prob (B:=B) ht R u₀.le
  have := evolve_prob (M:=samples B (Fin n)) r ht.1
  have := conditioned_prob r ht.1 h
  exact joined (M:=evolve (samples B (Fin n)) t) (exchange_event r ht.1) kp kn u₀.le
    (price_pos P R).le (likelihood G P ht f np ep u b)
    ((map_tv (run_meas r ht.1)).trans (cond_tv v h)) (regular_tv ht R u₀.le k) (size_nn R)

def TVRate (B : IntervalBackground) (ε C d : ℝ) :=
  ∀ {n k : ℕ}, 0 < k → ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
    distance B kn t ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))

lemma TVRate.supremum (h : TVRate B ε C d) (kp : 0 < k) (kn : k ≤ n) :
    bulkSupOn (distance B kn) B.T ≤
      C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2)) :=
  CoulombR3.Section4.Energy.sup_le B.hT.le (h kp kn)

lemma TVRate.limit (h : TVRate B ε C d) (dp : 0 < d) (small : ε < 1/12)
    (kp : 0 < k) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
      distance B kn t < δ := by
  have b := ((decay_power (show -(1/2:ℝ)+ε/2 < 0 by linarith)).const_mul (k:ℝ)).sqrt
  have e := ((decay_power (neg_neg_of_pos dp)).const_mul C).add (b.const_mul C)
  simp only [mul_zero,Real.sqrt_zero,add_zero] at e
  intro δ u
  exact (e.eventually (gt_mem_nhds u)).mono fun n a kn t ht => (h kp kn t ht).trans_lt a

/-- The event is conditioned only when it has at least half the mass.
Otherwise the polynomial error already pays for total variation one. -/
theorem tv_rate (G : FlowData a T) (P : Density T)
    (f : P.f = G.f) (ep : 0 < ε) (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ TVRate G.extended ε L d := by
  obtain ⟨D,d,bp,dp,b⟩ := all_sizes (event_high h)
  let R := max C G.extended.C0
  let L := max (2*D) (constant P R)
  refine ⟨L,d,lt_of_lt_of_le (constant_pos P R) (le_max_right ..),dp,?_⟩
  intro n k kp kn t ht
  have np := kp.trans_le kn
  have g : 1-D*(n:ℝ)^(-d) ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n) :=
    (b n np).trans (measureReal_mono (fun _ hy => High.valid hy))
  have a : P.f t = G.extended.f t :=
    (congrFun f t).trans (G.f_eq ht).symm
  have l := rate_case (event_m _ _ _ _ n) g (by positivity)
    (Real.sqrt_nonneg ((k:ℝ)*scale n ε))
    (distance_one (B:=G.extended) (by exact_mod_cast np) kn ht)
    (one_time G P ht a kp kn ep (le_max_left C G.extended.C0)) (constant_pos P R)
  rw [←mul_assoc] at l
  rw [show -(1/2:ℝ)+ε/2 = CoulombR3.Section4.Energy.expo ε by unfold CoulombR3.Section4.Energy.expo;ring]
  exact l.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))

def clip (B : IntervalBackground) (s : ℝ) : Seg B.T :=
  ⟨max 0 (min B.T s),le_max_left ..,max_le B.hT.le (min_le_left ..)⟩

lemma clip_c (B : IntervalBackground) : Continuous (clip B) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clip_eq (ht : t ∈ Icc 0 B.T) : (clip B t).val = t := by
  simp [clip,min_eq_right ht.2,max_eq_right ht.1]

def states (B : IntervalBackground) (x : Free n) (t : ℝ) :=
  run x.val (clip B t).val

lemma states_c (B : IntervalBackground) (np : 0 < (n:ℝ)) :
    Continuous (uncurry (states (n:=n) B)) := by
  have u := ((safe_track np B.hT.le).comp (continuous_fst (Y:=ℝ))).eval
    ((clip_c B).comp continuous_snd)
  exact u.congr fun p => track_apply np p.1.property (clip B p.2)

def excess (B : IntervalBackground) (i : Fin n) (x : Free n) (t : ℝ) :=
  (rhs (states B x t) i).2 - B.E (clip B t) (states B x t i).1

lemma excess_c (B : IntervalBackground) (np : 0 < (n:ℝ)) (i : Fin n) :
    Continuous (uncurry (excess B i)) := by
  have c := states_c B np
  have h := rhs_smooth.continuousOn.comp_continuous c
    (fun p => safe_run np p.1.property (clip B p.2).property.1)
  have r := B.hE_cont.comp_continuous
    (((clip_c B).subtypeVal.comp continuous_snd).prodMk ((continuous_apply i).comp c).fst)
    (fun p => ⟨(clip B p.2).property,trivial⟩)
  exact ((continuous_apply i).comp h).snd.sub r

lemma residual_on (B : IntervalBackground) (i : Fin n) (x : Free n)
    (ht : t ∈ Icc 0 B.T) :
    Rates.residual B x.val i t = ∫ u in (0:ℝ)..t, excess B i x u := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  simp only [excess,states,clip_eq (B:=B) (t:=u) ⟨hu.1.le,hu.2.le.trans ht.2⟩]

lemma residual_c (np : 0 < (n:ℝ)) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    Continuous fun x : Free n => Rates.residual B x.val i t := by
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (excess_c B np i) 0 t).congr ?_
  exact fun _ => (residual_on B i _ ht).symm

lemma time_residual (B : IntervalBackground) (np : 0 < (n:ℝ)) (i : Fin n) (x : Free n) :
    ContinuousOn (Rates.residual B x.val i) (Icc 0 B.T) := by
  have c : Continuous (excess B i x) :=
    parameter (excess_c B np i) x
  have b := intervalIntegral.continuousOn_primitive_interval'
    (c.intervalIntegrable (μ:=volume) 0 B.T) left_mem_uIcc
  rw [uIcc_of_le B.hT.le] at b
  exact b.congr fun _ ht => residual_on B i x ht

lemma time_error (B : IntervalBackground) (np : 0 < (n:ℝ)) (i : Fin n) (x : Free n) :
    ContinuousOn (Rates.atTime B x.val i) (Icc 0 B.T) := by
  have c : ContinuousOn (fun t => run x.val t i) (Icc 0 B.T) :=
    continuousOn_pi.mp ((run_spec np x.property).2.1.mono Icc_subset_Ici_self) i
  exact (((c.fst.sub (B.hΦ_cont_pos _)).norm).add
    ((c.snd.sub (B.hΦ_cont_vel _)).norm)).add (time_residual B np i x).norm

lemma phase_error (G : FlowData a T) (np : 0 < (n:ℝ)) (i : Fin n)
    (ht : t ∈ Icc 0 T) :
    Continuous (fun x : Free n => Rates.atTime G.extended x.val i t) := by
  let : NeZero n := ⟨by exact_mod_cast np.ne'⟩
  have c := (continuous_apply i).comp (fixed_on (s:=safe 0) np (fun _ h => h) ht.1)
  have v : Continuous (fun x : Free n => G.Φ t (x.val i)) :=
    G.joint.comp (continuous_const.prodMk ((continuous_apply i).comp continuous_subtypeVal))
  exact (((c.fst.sub v.fst).norm).add ((c.snd.sub v.snd).norm)).add (residual_c (B:=G.extended) np i ht).norm

lemma error_meas (G : FlowData a T) (np : 0 < (n:ℝ)) (i : Fin n) :
    AEMeasurable (fun x => Rates.error G.extended x i) (samples G.extended (Fin n)) := by
  rw [←Measure.restrict_eq_self_of_ae_mem (safe_ae G.extended n)]
  apply aemeasurable_restrict_of_measurable_subtype (open_safe 0).measurableSet
  exact sup_meas (F:=fun x : Free n => Rates.atTime G.extended x.val i)
    (T:=T) (fun _ ht => phase_error G np i ht)
    (fun x => isCompact_Icc.bddAbove_image (time_error G.extended np i x))

lemma error_le (B : IntervalBackground) (np : 0 < (n:ℝ)) (h : x ∈ safe 0)
    (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    Rates.atTime B x i t ≤ Rates.error B x i :=
  at_le_sup (time_error B np i ⟨x,h⟩) ht

section
open ProbabilityTheory

variable {M N : Measure (State n)} {H : Set X}

variable {f : Fin n → State n → ℝ}

lemma restricted_exchange (B : IntervalBackground) (m : MeasurableSet E) (s : Symmetric E) :
    Exchangeable ((samples B (Fin n)).restrict E) := by
  intro e
  have a := (samples_preserve B e).restrict_preimage m
  rw [show relabel e ⁻¹' E = E by ext;exact s.iff _ _] at a
  exact a
end

section
open ProbabilityTheory

variable {M N : Measure (State n)} {H : Set X}

variable {f : Fin n → State n → ℝ}

lemma restricted_sum (np : 0 < (n:ℝ)) (m : MeasurableSet E) (s : Symmetric E) (w : Covariant f)
    (me : ∀ i, AEMeasurable (f i) (samples B (Fin n))) (p : ∀ i x, 0 ≤ f i x)
    {g : State n → ℝ} (ig : IntegrableOn g E (samples B (Fin n)))
    (b : ∀ᵐ x ∂(samples B (Fin n)).restrict E, (∑ j, f j x)/n ≤ g x)
    (a : Fin k → Fin n) :
    IntegrableOn (fun x => ∑ i, f (a i) x) E (samples B (Fin n)) ∧
    (∫ x in E, ∑ i, f (a i) x ∂samples B (Fin n)) ≤ k * ∫ x in E, g x ∂samples B (Fin n) := by
  have v (i) : IntegrableOn (f i) E (samples B (Fin n)) := by
    apply (ig.integrable.mul_const (n:ℝ)).mono' (me i).restrict.aestronglyMeasurable
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (p i x)]
    exact (Finset.single_le_sum (f:=fun j => f j x) (fun j _ => p j x)
      (Finset.mem_univ i)).trans ((div_le_iff₀ np).mp hx)
  refine ⟨integrable_finsetSum (f:=fun i => f (a i)) _ (fun i _ => v (a i)),?_⟩
  rw [share_some np (restricted_exchange B m s) (ae_restrict_of_ae (safe_ae B n)) w v a]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae ((integrable_finsetSum _ (fun j _ => (v j).integrable)).div_const _)
      ig b) (Nat.cast_nonneg _)

def score (B : IntervalBackground) (i : Fin n) (x : State n) :=
  Rates.error B x i ^ 2

def selected (B : IntervalBackground) (a : Fin k → Fin n) (x : State n) :=
  ∑ i, score B (a i) x

theorem good_scores (G : FlowData a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (a : Fin k → Fin n) :
    IntegrableOn (selected G.extended a) (event G.extended C c ε n)
      (samples G.extended (Fin n)) ∧
    (∫ x in event G.extended C c ε n, selected G.extended a x ∂samples G.extended (Fin n)) ≤
      k * scale n ε ^ 2 := by
  let B := G.extended
  let S := event B C c ε n
  have w : Covariant (score (n:=n) B) := fun e x h i =>
    congrArg (· ^ 2) (relabel_error e np h B i)
  have h := restricted_sum (B:=B) np (event_m B C c ε n) (event_symm B C c ε n) w
    (fun i => (error_meas G np i).pow_const 2) (fun _ _ => sq_nonneg _)
    (g:=fun _ => scale n ε ^ 2) (integrable_const _)
    ((ae_restrict_mem (event_m B C c ε n)).mono fun x hx =>
      (event_strong np hx).trans_eq (scale_sq np ε).symm) a
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))⟩
  exact int_const_le (μ:=(samples B (Fin n)).restrict S)
    (by rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]; exact measureReal_le_one)
    (sq_nonneg _)
end

end CoulombR12.Marginal
end
