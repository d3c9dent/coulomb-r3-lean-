import CoulombR12.Convergence.Moments

/-! Symmetric good event and the density of the conditioned flow. -/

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

lemma samples_preserve (B : IntervalBackground) (e : Perm n) :
    MeasurePreserving (relabel e) (samples B (Fin n)) (samples B (Fin n)) := by
  have := Energy.prob (origin B)
  exact relabel_preserve (Energy.law B 0) e

section
open Diagonal

lemma relabel_error (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (B : IntervalBackground)
    (i : Fin n) : Rates.error B (relabel e x) i = Rates.error B x (e i) := by
  apply congrArg sSup
  apply Set.EqOn.image_eq
  intro t ht
  have a : Rates.residual B (relabel e x) i t = Rates.residual B x (e i) t := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    simp only [relabel_run e np h hs.1.le,relabel_rhs,relabel]
  rw [Rates.atTime,Rates.atTime,a,relabel_run e np h ht.1]
  rfl

lemma relabel_label (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (B : IntervalBackground)
    (i : Fin n) : labelSup B (relabel e x) i = labelSup B x (e i) := by
  apply congrArg sSup
  apply Set.EqOn.image_eq
  intro t ht
  dsimp only [labelDist]
  rw [relabel_run e np h ht.1]
  rfl
end

def event (B : IntervalBackground) (C c ε : ℝ) (n : ℕ) :=
  hull (High.domain B (fun _ x => Rates.Good B C c ε x ∧ inside B x) n)

lemma event_m (B : IntervalBackground) (C c ε : ℝ) (n : ℕ) : MeasurableSet (event B C c ε n) :=
  hull_m High.dom_meas

lemma event_symm (B : IntervalBackground) (C c ε : ℝ) (n : ℕ) :
    Symmetric (event B C c ε n) := hull_symm _

lemma event_high (h : High B (fun _ => Rates.Good B C c ε)) :
    High B (fun n x => x ∈ event B C c ε n) :=
  (h.both (inside_high B)).full.mono (Eventually.of_forall fun _ _ hx => subset_hull _ hx)

lemma decode (h : x ∈ event B C c ε n) :
    ∃ (e : Perm n) (y : State n), Rates.Good B C c ε y ∧ inside B y ∧ x = relabel e y := by
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  change relabel e x ∈ High.domain B (fun _ u => Rates.Good B C c ε u ∧ inside B u) n at he
  have a : Rates.Good B C c ε (relabel e x) ∧ inside B (relabel e x) := High.valid he
  exact ⟨e.symm,relabel e x,a.1,a.2,by funext i;simp [relabel]⟩

lemma event_safe : event B C c ε n ⊆ safe 0 := by
  intro x h
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  exact relabel_safe e g.init

lemma event_inside (h : x ∈ event B C c ε n) : inside B x := by
  obtain ⟨e,y,_,v,rfl⟩ := decode h
  exact fun i => v (e i)

section
variable (np : 0 < (n:ℝ)) (h : x ∈ event B C c ε n)

include np h

lemma event_phase (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    ‖run x t i‖ ≤ C := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  rw [relabel_run e np g.init ht.1]
  exact g.phase t ht (e i)

lemma event_strong : (∑ i, Rates.error B x i ^ 2) / n ≤ (n:ℝ)^(-1+ε) := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  simp_rw [relabel_error e np g.init]
  rw [Equiv.sum_comp e (fun i => Rates.error B y i ^ 2)]
  exact g.strong

lemma event_label (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ≤ Rates.error B x i := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  rw [labelDist,relabel_run e np g.init ht.1,relabel_error e np g.init]
  exact label_le g (e i) ht

lemma event_average : (∑ i, labelSup B x i) / n ≤ (n:ℝ)^(-1+ε) := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  simp_rw [relabel_label e np g.init]
  rw [Equiv.sum_comp e (labelSup B y)]
  exact label_mean g

lemma event_pair (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    ‖B.Φ t (x i) - run x t i‖ ≤ Rates.error B x i := by
  rw [norm_sub_rev,Prod.norm_def]
  apply le_trans _ (event_label np h i ht)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
end

section
open ProbabilityTheory

variable {M N : Measure (State n)} {H : Set X}

lemma exchange_samples (B : IntervalBackground) (n : ℕ) :
    Exchangeable (samples B (Fin n)) := samples_preserve B

def conditioned (B : IntervalBackground) (E : Set (State n)) (t : ℝ) :=
  evolve (ProbabilityTheory.cond (samples B (Fin n)) E) t

lemma conditioned_prob (np : 0 < (n:ℝ)) (ht : 0 ≤ t)
    (p : samples B (Fin n) E ≠ 0) : IsProbabilityMeasure (conditioned B E t) := by
  have := cond_isProbabilityMeasure p
  exact evolve_prob np ht

lemma exchange_event (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Exchangeable (conditioned B (event B C c ε n) t) :=
  ((exchange_samples B n).cond (event_m ..) (event_symm B C c ε n)).evolve_at np
    ((cond_mem _ (event_m ..)).mono fun _ hx => event_safe hx) ht
end

def reference (B : IntervalBackground) (t : ℝ) (x : State n) : State n :=
  fun i => B.Φ t (x i)

lemma ref_m (B : IntervalBackground) (t : ℝ) (n : ℕ) :
    Measurable (reference (n:=n) B t) :=
  Measurable.of_eval fun i => (B.hΦ_meas t).comp (measurable_pi_apply i)

def recovered (B : IntervalBackground) (t : ℝ) (x : State n) :=
  reference B t (reverseAt t x)

lemma recovered_m (B : IntervalBackground) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (recovered (n:=n) B t) := (ref_m B t n).comp (reverse_m np ht)

lemma weight_run (G : FlowData a T) (np : 0 < (n:ℝ))
    (ht : t ∈ Icc 0 T) (x : State n) :
    productWeight (G.extended.f t) (recovered G.extended t (run x t)) =
    productWeight (G.extended.f 0) x := by
  rw [recovered,reverse_run np ht.1]
  simp only [productWeight,reference,transported G ht]

section
open ProbabilityTheory

variable {M N : Measure (State n)} {H : Set X}

def density (B : IntervalBackground) (E : Set (State n)) (t : ℝ) (y : State n) :=
  (samples B (Fin n) E)⁻¹ * productWeight (B.f t) (recovered B t y)

lemma density_m (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (density B E t) :=
  measurable_const.mul ((weight_m (B.hf_meas t) n).comp (recovered_m B np ht))

lemma samples_density (B : IntervalBackground) (n : ℕ) :
    samples B (Fin n) = volume.withDensity (productWeight (B.f 0)) :=
  product_density (B.hf_meas 0) n

/-- The density on the image is evaluated on the characteristics from
the recovered initial configuration. -/
theorem conditioned_density (G : FlowData a T)
    (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T) (s : E ⊆ safe 0) (m : MeasurableSet E) :
    conditioned G.extended E t =
      (volume.restrict (forward t E)).withDensity (density G.extended E t) := by
  ext F mf
  have k := m.inter (mf.preimage (run_meas np ht.1))
  rw [conditioned,CoulombR3.Section4.Marginal.evolve,Measure.map_apply (run_meas np ht.1) mf,
    ProbabilityTheory.cond_apply m,withDensity_apply _ mf,Measure.restrict_restrict mf,
    forward_inter,CoulombR3.Section4.Marginal.forward,Orbit.transport np ht.1 (inter_subset_left.trans s) k]
  simp only [density,weight_run G np ht]
  rw [lintegral_const_mul _ (weight_m (G.extended.hf_meas 0) n),samples_density,withDensity_apply _ k]
end

end CoulombR12.Marginal
end
