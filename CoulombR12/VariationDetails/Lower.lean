import CoulombR12.VariationDetails.Jensen

/-! Exchangeability at time t and Jensen on the original law give the quadratic with the complement probability. -/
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

abbrev lawAt (B : IntervalBackground) (kn : k ≤ n) (t : ℝ) :=
  trueLaw (Energy.law B 0) kn t

theorem probability (B : IntervalBackground) (kn : k ≤ n) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    IsProbabilityMeasure (lawAt B kn t) := by
  have := evolve_prob (M:=samples B (Fin n)) np ht
  exact marginal_prob (M:=evolve (samples B (Fin n)) t) kn

theorem lower (e : Partition n k m) (kn : k ≤ n) (np : 0 < (n:ℝ)) (ht : 0 ≤ t)
    (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (hA : MeasurableSet A)
    (eqa : a = (lawAt B kn t).real A - r) :
    Integrable (fun x => testSum e a r A (run x t)) (samples B (Fin n)) ∧
    m*a^2/4 ≤ ∫ x, testSum e a r A (run x t) ∂samples B (Fin n) := by
  let U := samples B (Fin n)
  let Y := evolve U t
  have := evolve_prob (M:=U) np ht
  have := marginal_prob (M:=Y) kn
  have ex : Exchangeable Y := (exchange_samples B n).evolve_at np (Averages.safe_ae B n) ht
  obtain ⟨i,h⟩ := mean_test ex kn e hA (logTest_int r₀ r₁ ha hA)
  have p : MeasurePreserving (fun x : State n => run x t) U Y := ⟨run_meas np ht,rfl⟩
  refine ⟨(p.integrable_comp i.aestronglyMeasurable).mpr i,?_⟩
  have g : (∫ x, testSum e a r A x ∂Y) =
      ∫ x, testSum e a r A (run x t) ∂samples B (Fin n) :=
    integral_map p.measurable.aemeasurable i.aestronglyMeasurable
  rw [←g,h,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (logTest_lower r₀ r₁ ha hA eqa) (Nat.cast_nonneg m)

theorem quadratic (e : Partition n k m) (kn : k ≤ n) (G : FlowData b T) (P : Density T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t) (np : 0 < (n:ℝ))
    (u : C ≤ R) (c ε : ℝ) (hA : MeasurableSet A)
    (hr : r = (copies (Energy.law G.extended t) k).real A)
    (eqa : a = (lawAt G.extended kn t).real A - r) :
    m*a^2/4 ≤ Real.log (1+Real.exp (exponent P R*(n*scale n ε))) +
      m*|a|/2*(samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ := by
  have := probability G.extended kn np ht.1
  have := Energy.prob (B:=G.extended) ht
  subst r
  have ha : |a| ≤ 1 := by rw [eqa]; exact (gap_le _ _ hA).trans (tv_one _ _)
  obtain ⟨i,h⟩ := lower e kn np ht.1 measureReal_nonneg measureReal_le_one ha hA eqa
  exact h.trans (jensen (event_m ..) i
    (fun x _ => bad e ha measureReal_nonneg measureReal_le_one A (run x t))
    (good e G P ht f np u c ε ha hA rfl))

end
end CoulombR12.VariationDetails
