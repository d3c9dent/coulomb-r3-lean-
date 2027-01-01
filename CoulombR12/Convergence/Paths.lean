import CoulombR12.Convergence.Variation

/-! Tagged trajectories in the uniform topology and fixed-order coupling. -/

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

def characteristic (B : IntervalBackground) (z : PhasePoint) : Path B.T PhasePoint :=
  ⟨fun u => B.Φ u z, continuousOn_iff_continuous_domRestrict.mp
    ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z))⟩

lemma characteristic_m (B : IntervalBackground) : Measurable (characteristic B) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => B.hΦ_meas _

def pathLaw (B : IntervalBackground) := (law B 0).map (characteristic B)

lemma path_prob (B : IntervalBackground) : IsProbabilityMeasure (pathLaw B) :=
  (Measure.isProbabilityMeasure_map_iff (characteristic_m B).aemeasurable).mpr (Energy.prob (origin B))

def independent (B : IntervalBackground) (kn : k ≤ n) (x : State n) :=
  fun i : Fin k => characteristic B (x (Fin.castLE kn i))

theorem independent_law (B : IntervalBackground) (kn : k ≤ n) :
    MeasurePreserving (independent B kn) (samples B (Fin n)) (copies (pathLaw B) k) := by
  have := Energy.prob (origin B)
  have := path_prob B
  have l : MeasurePreserving (characteristic B) (law B 0) (pathLaw B) :=
    ⟨characteristic_m B,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin k => law B 0) (fun _ => pathLaw B)
    (f:=fun _ => characteristic B) (fun _ => l)).comp
    (select_preserve (law B 0) (Fin.castLEEmb kn).injective)

def pathGap (B : IntervalBackground) (kn : k ≤ n) (x : State n) :=
  ‖paths B.T kn x - independent B kn x‖

lemma pathGap_m (B : IntervalBackground) (kn : k ≤ n) : Measurable (pathGap B kn) :=
  ((paths_m B.T kn).sub (independent_law B kn).measurable).norm

lemma chosen_nonneg (B : IntervalBackground) (a : Fin k → Fin n) (x : State n) :
    0 ≤ selected B a x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pathGap_sq (B : IntervalBackground) (kn : k ≤ n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) :
    pathGap B kn x ^ 2 ≤ selected B (Fin.castLE kn) x := by
  have l : pathGap B kn x ≤ Real.sqrt (selected B (Fin.castLE kn) x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
    intro t
    let j := Fin.castLE kn i
    change ‖run x t j - B.Φ t (x j)‖ ≤ _
    rw [Prod.norm_def]
    apply le_trans _ (le_trans (error_le B np h j t.property) _)
    swap
    · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (chosen_nonneg ..)]
      exact Finset.single_le_sum (f:=fun i => score B (Fin.castLE kn i) x) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    unfold Rates.atTime
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans_eq (Real.sq_sqrt (chosen_nonneg ..))

theorem path_bound (G : FlowData a T) (kn : k ≤ n) (np : 0 < (n:ℝ))
    (C c ε : ℝ) (dp : 0 < δ) :
    (samples G.extended (Fin n)).real {x | δ ≤ pathGap G.extended kn x} ≤
      k * (n:ℝ)^(-1+ε)/δ^2 + (samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ := by
  rw [←scale_sq np]
  have g := good_scores G np C c ε (Fin.castLE kn)
  exact on_event_markov (event_m ..) (fun x a =>
    (pow_le_pow_left₀ dp.le a.1 2).trans (pathGap_sq _ kn np (event_safe a.2)))
    (chosen_nonneg _ _) g.1 g.2 (by positivity)

def PathConvergence (B : IntervalBackground) (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
    (samples B (Fin n)).real {x | δ ≤ pathGap B kn x} < ζ

lemma bad_small (h : High B (fun _ => Rates.Good B C c ε)) :
    Tendsto (fun n => (samples B (Fin n)).real (event B C c ε n)ᶜ) atTop (𝓝 0) := by
  have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (event_high h).limit
  rw [ENNReal.toReal_zero] at v
  exact v

theorem path_limit (G : FlowData a T) (k : ℕ) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    PathConvergence G.extended k := by
  intro δ dp ζ zp
  have a := (((decay_power (show -1+ε < 0 by linarith)).const_mul (k:ℝ)).div_const (δ^2)).add
    (bad_small h)
  rw [mul_zero,zero_div,zero_add] at a
  filter_upwards [a.eventually (gt_mem_nhds zp),eventually_gt_atTop (0:ℕ)] with n b np kn
  exact (path_bound G kn (by exact_mod_cast np) C c ε dp).trans_lt b

def target (B : IntervalBackground) (kn : k ≤ n) (t : ℝ) (x : State n) :=
  first kn (reference B t x)

def costAt (B : IntervalBackground) (kn : k ≤ n) (t : ℝ) (x : State n) :=
  jointSq (actual kn t x) (target B kn t x)

lemma actual_law (B : IntervalBackground) (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : 0 ≤ t) :
    MeasurePreserving (actual kn t) (samples B (Fin n)) (trueLaw (law B 0) kn t) :=
  ⟨(first_m kn).comp (run_meas np ht),(Measure.map_map (first_m kn) (run_meas np ht)).symm⟩

lemma ref_law (n : ℕ) (ht : t ∈ Icc 0 B.T) :
    MeasurePreserving (reference B t) (samples B (Fin n)) (copies (law B t) n) := by
  have := Energy.prob ht
  exact measurePreserving_pi (fun _ => law B 0) (fun _ => law B t)
    (f:=fun _ => B.Φ t) (fun _ => law_flow ht)

lemma target_law (kn : k ≤ n) (ht : t ∈ Icc 0 B.T) :
    MeasurePreserving (target B kn t) (samples B (Fin n)) (copies (law B t) k) := by
  have := Energy.prob ht
  exact (select_preserve (law B t) (Fin.castLEEmb kn).injective).comp (ref_law n ht)

def jointDist (B : IntervalBackground) (kn : k ≤ n) (t : ℝ) :=
  jointW2 (trueLaw (law B 0) kn t) (copies (law B t) k)

theorem joint_bound (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T)
    (i : Integrable (costAt B kn t) (samples B (Fin n))) :
    jointDist B kn t ^ 2 ≤ ∫ x, costAt B kn t x ∂samples B (Fin n) := by
  rw [jointDist,jointW2,Real.sq_sqrt (infCost_nn jointSq_nn _ _)]
  exact coupling (actual_law B np kn ht.1) (target_law kn ht) (joint_m k) jointSq_nn i

def site (B : IntervalBackground) (t : ℝ) (i : Fin n) (x : State n) :=
  sq (run x t i) (B.Φ t (x i))

lemma site_m (B : IntervalBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) (i : Fin n) :
    Measurable (site B t i) := by
  have c : Measurable (fun x : State n => run x t i) := (measurable_pi_apply i).comp (run_meas np ht)
  have d : Measurable (fun x : State n => B.Φ t (x i)) :=
    (B.hΦ_meas t).comp (measurable_pi_apply i)
  exact ((c.fst.sub d.fst).norm.pow_const 2).add ((c.snd.sub d.snd).norm.pow_const 2)

lemma site_cov (B : IntervalBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Covariant (site (n:=n) B t) := by
  intro e x h i
  rw [site,relabel_run e np h ht]
  rfl

lemma cost_le_score (np : 0 < (n:ℝ)) (kn : k ≤ n) (ht : t ∈ Icc 0 B.T)
    (h : x ∈ event B C c ε n) :
    costAt B kn t x ≤ selected B (Fin.castLE kn) x := by
  unfold costAt jointSq selected
  apply Finset.sum_le_sum
  intro i _
  let j := Fin.castLE kn i
  change sq (run x t j) (B.Φ t (x j)) ≤ Rates.error B x j ^ 2
  have b := event_label np h j ht
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ labelDist B x j t by unfold labelDist;positivity) b 2)
  unfold CoulombR3.Section4.Quadratic.sq labelDist
  nlinarith [mul_nonneg (norm_nonneg ((run x t j).1-(B.Φ t (x j)).1))
    (norm_nonneg ((run x t j).2-(B.Φ t (x j)).2))]

lemma site_bound (G : FlowData a T) (ht : t ∈ Icc 0 T)
    (h : inside G.extended x) (i : Fin n) :
    site G.extended t i x ≤ 2 * sq (run x t i) 0 + 4*G.extended.C0^2 := by
  have v : ‖G.extended.Φ t (x i)‖ ≤ G.extended.C0 := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (h.flow ht i)
  have d := sq_ball (show ‖(0:PhasePoint)‖ ≤ 0 by simp) v
  unfold site
  linarith [sq_add (run x t i) 0 (G.extended.Φ t (x i))]

def siteCap (B : IntervalBackground) := 12 + 8*B.C0^2

lemma site_mean (G : FlowData a T) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T)
    (h : x ∈ region G.extended n) :
    (∑ i, site G.extended t i x) / n ≤ siteCap G.extended * initial x := by
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (fun i _ => site_bound G ht h.2 i)) np.le).trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,add_div]
  rw [mul_div_assoc,mul_div_assoc (4:ℝ),mul_div_cancel_left₀ _ np.ne']
  have a := phase_cap (B:=G.extended) np h.1 ht h.2.base
  unfold phaseMoment CoulombR3.Section4.Matching.mean at a
  unfold siteCap
  linarith [mul_le_mul_of_nonneg_left (initial_one x) (sq_nonneg G.extended.C0)]

lemma cost_m (B : IntervalBackground) (kn : k ≤ n) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (costAt B kn t) :=
  Finset.measurable_fun_sum Finset.univ fun i _ => site_m B np ht (Fin.castLE kn i)

lemma good_cost (G : FlowData a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    IntegrableOn (costAt G.extended kn t) (event G.extended C c ε n)
      (samples G.extended (Fin n)) ∧
    (∫ x in event G.extended C c ε n, costAt G.extended kn t x ∂samples G.extended (Fin n)) ≤
      k * scale n ε ^ 2 := by
  let B := G.extended
  have g := good_scores G np C c ε (Fin.castLE kn)
  have a := (ae_restrict_mem (μ:=samples B (Fin n)) (event_m B C c ε n)).mono fun x hx =>
    cost_le_score np kn ht hx
  have i : IntegrableOn (costAt B kn t) (event B C c ε n) (samples B (Fin n)) :=
    g.1.integrable.mono' (cost_m B kn np ht.1).aestronglyMeasurable
      (a.mono fun x b => (Real.norm_of_nonneg (jointSq_nn ..)).le.trans b)
  exact ⟨i,(integral_mono_ae i g.1 a).trans g.2⟩

lemma initial_int (B : IntervalBackground) (n : ℕ) [NeZero n] :
    Integrable initial (samples B (Fin n)) := by
  simpa using (initial_moment B (p:=1) le_rfl (by norm_num) n).1

theorem bad_cost [NeZero n] (G : FlowData a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    IntegrableOn (costAt G.extended kn t) (event G.extended C c ε n)ᶜ
      (samples G.extended (Fin n)) ∧
    (∫ x in (event G.extended C c ε n)ᶜ, costAt G.extended kn t x ∂samples G.extended (Fin n)) ≤
      k * (siteCap G.extended * ∫ x in (event G.extended C c ε n)ᶜ,
        initial x ∂samples G.extended (Fin n)) := by
  let B := G.extended
  rw [←integral_const_mul]
  exact restricted_sum np (event_m B C c ε n).compl (event_symm B C c ε n).compl
    (site_cov B np ht.1) (fun i => (site_m B np ht.1 i).aemeasurable) (fun _ _ => sq_nn ..)
    ((initial_int B n).const_mul (siteCap B)).restrict
    (ae_restrict_of_ae ((in_region B n).mono (fun _ h => site_mean G np ht h))) (Fin.castLE kn)

def remainder (B : IntervalBackground) (C c ε : ℝ) (n : ℕ) :=
  ∫ x in (event B C c ε n)ᶜ, initial x ∂samples B (Fin n)

lemma initial_bound (B : IntervalBackground) (E : Set (State n)) [NeZero n] :
    (∫ x in E, initial x ∂samples B (Fin n)) ≤
      initialCap B 2 ^ ((1:ℝ)/2) * (samples B (Fin n)).real E ^ (1-(1:ℝ)/2) := by
  have a (x : State n) := Real.norm_of_nonneg (zero_le_one.trans (initial_one x))
  have b := initial_moment B (p:=2) (by norm_num) (by norm_num) n
  have m : Integrable (fun x => ‖initial x‖ ^ (2:ℝ)) (samples B (Fin n)) ∧
      (∫ x, ‖initial x‖ ^ (2:ℝ) ∂samples B (Fin n)) ≤ initialCap B 2 := by
    simpa only [a] using b
  have w := restricted_power (initial_m n).aemeasurable (p:=1) one_pos
    (by norm_num : (1:ℝ) < 2) m.1 m.2 E
  simpa only [Real.rpow_one,a] using w

lemma remainder_limit (h : High B (fun _ => Rates.Good B C c ε)) :
    Tendsto (remainder B C c ε) atTop (𝓝 0) := by
  have v := (zero_power (bad_small h) (show (0:ℝ) < 1-1/2 by norm_num)).const_mul
    (initialCap B 2 ^ ((1:ℝ)/2))
  rw [mul_zero] at v
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
    zero_le_one.trans (initial_one x)) ?_ v
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  let : NeZero n := ⟨np.ne'⟩
  exact initial_bound _ _

def allowance (B : IntervalBackground) (C c ε : ℝ) (k n : ℕ) :=
  k * (n:ℝ)^(-1+ε) + k * (siteCap B * remainder B C c ε n)

lemma allowance_small (h : High B (fun _ => Rates.Good B C c ε)) (small : ε < 1/12)
    (k : ℕ) : Tendsto (allowance B C c ε k) atTop (𝓝 0) := by
  have a := ((decay_power (show -1+ε < 0 by linarith)).const_mul (k:ℝ)).add
    (((remainder_limit h).const_mul (siteCap B)).const_mul (k:ℝ))
  simp only [mul_zero,add_zero] at a
  exact a

theorem cost_bound (G : FlowData a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    jointDist G.extended kn t ^ 2 ≤ allowance G.extended C c ε k n := by
  let : NeZero n := ⟨by exact_mod_cast np.ne'⟩
  have a := good_cost G np C c ε kn ht
  have b := bad_cost G np C c ε kn ht
  have i := a.1.union b.1
  rw [union_compl_self,integrableOn_univ] at i
  apply (joint_bound np kn ht i).trans
  rw [←integral_add_compl (event_m _ C c ε n) i,allowance,←scale_sq np]
  exact add_le_add a.2 b.2

def JointConvergence (B : IntervalBackground) (k : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
    jointDist B kn t < δ

lemma joint_limit (G : FlowData a T) (k : ℕ) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    JointConvergence G.extended k := by
  intro δ dp
  have a := (allowance_small h small k).eventually (gt_mem_nhds (pow_pos dp 2))
  filter_upwards [a,eventually_gt_atTop (0:ℕ)] with n b np kn t ht
  have v := (cost_bound G (n:=n) (by exact_mod_cast np) C c ε kn ht).trans_lt b
  exact lt_of_not_ge fun z => v.not_ge (pow_le_pow_left₀ dp.le z 2)

def Fixed (B : IntervalBackground) (k : ℕ) :=
  PathConvergence B k ∧ JointConvergence B k ∧
  ∀ {n : ℕ} (kn : k ≤ n),
    MeasurePreserving (independent B kn) (samples B (Fin n)) (copies (pathLaw B) k)

def Conclusion (B : IntervalBackground) (ε : ℝ) :=
  (∃ C d : ℝ, 0 < C ∧ 0 < d ∧ TVRate B ε C d) ∧ ∀ k : ℕ, Fixed B k

theorem from_rates (G : FlowData a T) (P : Density T)
    (fit : P.f = G.f) (ep : 0 < ε) (small : ε < 1/12)
    (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    Conclusion G.extended ε :=
  ⟨tv_rate G P fit ep h,fun k => ⟨path_limit G k small h,joint_limit G k small h,
    fun kn => independent_law G.extended kn⟩⟩

end CoulombR12.Marginal
end
