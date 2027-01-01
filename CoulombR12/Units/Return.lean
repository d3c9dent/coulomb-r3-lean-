import CoulombR12.Units.Domain

/-! Scaling the weighted integral with a fixed Jacobian, including the
range where the old radius is at least one. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section4.MeanField (Evolution)
open CoulombR3.Section4.Units (Clock phase frame scaled cancel undo phase_inverse phase_apply
  density_law reverse_law)
namespace Units
open Returns
variable {T S b s t r R d η k : ℝ} {P : Density T} {Q : Density S}

variable {W : Weights}

theorem hit_maps (h : Clock b T S) (eq : Q.f = scaled b P.f) :
    MapsTo (dilation h.pos) (hit Q r ∩ domain S R d)
      (hit P (b^2*r) ∩ domain T (box b R) (b^3*d)) := by
  rintro ⟨⟨⟨s,x⟩,t⟩,v,w⟩ ⟨a,g⟩
  refine ⟨?_,dilation_maps h g⟩
  have hs : s ∈ Icc 0 S := g.1.2.1.1
  have ht : t ∈ Icc 0 S := g.1.2.2
  rw [dilation_apply]
  change dist (pos P ((b^3*s,b^2 • x),b^3*t) (b⁻¹ • v))
    (pos P ((b^3*s,b^2 • x),b^3*t) (b⁻¹ • w)) ≤ b^2*r
  rw [← pos_back h eq hs ht,← pos_back h eq hs ht,dist_eq_norm,← smul_sub,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

theorem pairWeight_conj (h : Clock b T S) (eq : Q.f = scaled b P.f) (W : Weights) (k : ℝ)
    {a : Test} (ha : a ∈ domain S R d) :
    pairWeight (change b W) Q k a = pairWeight W P k (dilation h.pos a) := by
  rcases a with ⟨⟨⟨s,x⟩,t⟩,v,w⟩
  have hs : s ∈ Icc 0 S := ha.1.2.1.1
  simp only [pairWeight,change,comp_apply,dilation_apply,pre_back h eq hs]

theorem factor_nn (bp : 0 < b) : 0 ≤ factor bp := abs_nonneg _

theorem weighted_rescale (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (W : Weights) (hk : 0 ≤ k) (R d r : ℝ) :
    weighted (change b W) Q R d k r ≤
      factor h.pos * weighted W P (box b R) (b^3*d) k (b^2*r) := by
  let μ := (tests S R d).restrict (hit Q r)
  let ν := (tests T (box b R) (b^3*d)).restrict (hit P (b^2*r))
  have m : Measure.map (dilation h.pos) μ ≤ ENNReal.ofReal (factor h.pos) • ν := by
    unfold μ ν
    rw [tests_domain,tests_domain,Measure.restrict_restrict (hit_closed Q r).measurableSet,
      Measure.restrict_restrict (hit_closed P _).measurableSet]
    exact map_restricted_le (dilation_meas h.pos)
      ((hit_closed P _).measurableSet.inter (domain_meas ..)) (hit_maps h eq) _ (volume_dilate _)
  have j : Integrable (pairWeight W P k) ν := (weight_integrable W P hk _ _).integrableOn
  have i := integral_mono_measure m (Eventually.of_forall (weight_nn W P k))
    (j.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map (dilation_meas h.pos).aemeasurable (weight_meas W P k).aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (factor_nn _),smul_eq_mul] at i
  refine le_trans (le_of_eq (integral_congr_ae ?_)) i
  have g : ∀ᵐ a ∂μ, a ∈ domain S R d := by
    apply ae_mono Measure.restrict_le_self
    rw [tests_domain]
    exact ae_restrict_mem (domain_meas ..)
  exact g.mono fun _ a => pairWeight_conj h eq W k a

theorem bounded_volume (W : Weights) (P : Density T) (R d r : ℝ) (hk : 0 ≤ k) :
    weighted W P R d k r ≤ (tests T R d).real univ := by
  have i := weight_integrable W P hk R d
  have e : weighted W P R d k r ≤ ∫ a, pairWeight W P k a ∂tests T R d :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (weight_nn W P k)) i
  refine e.trans ?_
  have t := integral_mono i (integrable_const (1:ℝ)) (weight_bound W P hk)
  simpa using t

theorem return_rescale (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (g : returnCondition W P) : returnCondition (change b W) Q := by
  intro R d η rp dp ep
  let δ := min η 1
  have δp : 0 < δ := lt_min ep zero_lt_one
  have e : 0 ≤ 3-δ := sub_nonneg.mpr ((min_le_right η 1).trans (by norm_num))
  let V := (tests S R d).real univ
  have vp : 0 ≤ V := measureReal_nonneg
  obtain ⟨k,C,k1,cp,j⟩ := g _ _ δ (box_pos h.pos rp) (mul_pos h.factor dp) δp
  have fp := factor_nn h.pos
  have bp := h.pos
  have kn := zero_le_one.trans k1
  let M := max (factor h.pos*C) V
  have mp : 0 ≤ M := vp.trans (le_max_right ..)
  refine ⟨k,M*(b^2)^(3-δ),k1,by positivity,?_⟩
  intro r hr hu
  refine le_trans (b:=M*(b^2*r)^(3-δ)) ?_ ?_
  · by_cases a : b^2*r < 1
    · refine (weighted_rescale h eq W kn R d r).trans ?_
      refine (mul_le_mul_of_nonneg_left (j _ (by positivity) a) fp).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
    · exact (bounded_volume _ _ _ _ _ kn).trans
        ((le_max_right _ V).trans (le_mul_of_one_le_right mp
          (Real.one_le_rpow (le_of_not_gt a) e)))
  rw [Real.mul_rpow (sq_nonneg _) hr.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu.le
    (sub_le_sub_left (min_le_left η 1) 3)) (by positivity)

theorem rescale_hypotheses (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (g : Hypotheses W P) : Hypotheses (change b W) Q :=
  ⟨mass_rescale h eq g.mass,elastic_rescale h eq g.elastic,return_rescale h eq g.returns⟩

end Units
end
end CoulombR12
