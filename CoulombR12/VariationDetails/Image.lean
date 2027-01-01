import CoulombR12.VariationDetails.Product

/-! Change variables on the collision-free image and compare arbitrary measurable nonnegative tests, without requiring the event to have positive mass. -/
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

/-- Restrict the original product sample, then push forward. The mass
of this measure is the probability of E, which need not be positive. -/
def restricted (B : IntervalBackground) (E : Set (State n)) (t : ℝ) :=
  evolve ((samples B (Fin n)).restrict E) t

theorem push (G : FlowData b T) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T)
    (s : E ⊆ safe 0) (m : MeasurableSet E) :
    restricted G.extended E t = (volume.restrict (forward t E)).withDensity
      (fun y => productWeight (G.extended.f t) (recovered G.extended t y)) := by
  ext F mf
  have k := m.inter (mf.preimage (run_meas np ht.1))
  rw [restricted,CoulombR3.Section4.Marginal.evolve,Measure.map_apply (run_meas np ht.1) mf,
    Measure.restrict_apply (mf.preimage (run_meas np ht.1)),inter_comm _ E,
    withDensity_apply _ mf,Measure.restrict_restrict mf,forward_inter,CoulombR3.Section4.Marginal.forward,
    Orbit.transport np ht.1 (inter_subset_left.trans s) k]
  simp only [weight_run G np ht]
  rw [samples_density,withDensity_apply _ k]

theorem domination (G : FlowData b T) (P : Density T) (ht : t ∈ Icc 0 T)
    (f : P.f t = G.extended.f t) (np : 0 < (n:ℝ)) (u : C ≤ R) (c ε : ℝ) :
    restricted G.extended (event G.extended C c ε n) t ≤
      ENNReal.ofReal (Real.exp (slopeBound P^2*(n*scale n ε))) •
      copies (referenceMeasure G.extended t R (scale n ε)) n := by
  have m := event_m G.extended C c ε n
  rw [push G np ht event_safe m,referenceMeasure,product_density (padded_m ..)]
  apply compare_density _ (run_image np ht.1 event_safe m)
  rintro _ ⟨x,h,rfl⟩
  rw [weight_run G np ht]
  exact product G P ht f np h u

theorem test (G : FlowData b T) (P : Density T) (ht : t ∈ Icc 0 T)
    (f : P.f t = G.extended.f t) (np : 0 < (n:ℝ)) (u : C ≤ R) (c ε : ℝ)
    (H : State n → ℝ≥0∞) (m : Measurable H) :
    (∫⁻ x in event G.extended C c ε n, H (run x t) ∂samples G.extended (Fin n)) ≤
      ENNReal.ofReal (Real.exp (slopeBound P^2*(n*scale n ε))) *
      ∫⁻ y, H y ∂copies (referenceMeasure G.extended t R (scale n ε)) n := by
  have a := lintegral_mono' (domination G P ht f np u c ε) (le_refl H)
  rw [restricted,CoulombR3.Section4.Marginal.evolve,lintegral_map m (run_meas np ht.1),lintegral_smul_measure] at a
  exact a

end
end CoulombR12.VariationDetails
