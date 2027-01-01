import CoulombR12.Convergence.Empirical

/-! Conservation of continuum energy on a normalized classical interval. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace CoulombR12.Energy
open CoulombR3.Section4.Quadratic hiding empirical_flow_eq supports massConst const_nn ball_cost margin spacing spacing_pos enough lower factor factor_pos flow_lip flow_ae lift_assign labelDist labelSup label_le label_sq phase_sq label_mean lifted upperConst upperConst_pos observed rates empirical_rate high_rate
open CoulombR12.Quadratic
open CoulombR3.Section4.Averages hiding safe_ae global initialD D_ae partition chebyshev prefactor D_high
open CoulombR12.Averages
open CoulombR3.Section4.Energy hiding law twin kinF potF space prob space_prob twin_prob densityCap cap_nn space_le sub_le momentCap cap_one per_site moment density density_meas density_nn fibre_int spatial_density kinetic_continuum potential_continuum fieldPower field_eq work_bd work_int work_eq loss_int loss_eq_field origin law_flow duo twin_flow pair_apart loss_bound forceLoss forceLoss_m power_integrable pe_int particle_pos_deriv potential_path powerF potential_step refKin refPower power_m kin_m field_bound kin_law ref_int power_fibre power_int kinetic_path power_expected kin_expected kinetic_step conservation kinF_nn potF_nn kinF_cont potF_cont power_cont powerF_cont derivatives current current_int field_integral pair_pick link_moment link_l2 cov_le variance_links pot_l2 pot_var link_mean pot_expectation interval_mass fluct worst slope slope_eq slope_m slope_cont fluct_cont worst_m worst_nn ref_zero along fluct_path drift worst_le worst_sq fluct_zero slope_second fluctCap worst_second worst_high pot_high inside inside_ae ae_high inside_high transported mean_move errors errors_nn kinetic_rate bias combined energy_rate edge_mean kin_cap initial_major initialCap initial_moment across travel kinetic_integral phase_cap combinedError peak coeff coeff_pos combined_nn error_cap combined_cap region region_meas in_region combined_cont combined_bdd peak_meas peak_cap fail_limit Vanishes from_moment dominated_initial Limits threshold threshold_small peak_small peak_vanishes all_sizes Success success limits_high Bounds
open CoulombR3.Section4.Matching

variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : FlowData a T}

def law (B : IntervalBackground) (t : ℝ) := phaseDensity (B.f t)

def twin (B : IntervalBackground) (t : ℝ) := (law B t).prod (law B t)

def kinF (B : IntervalBackground) (t : ℝ) := ∫ z, ke z ∂law B t

def potF (B : IntervalBackground) (t : ℝ) := (1/2:ℝ)*(∫ q, pe q.1 q.2 ∂twin B t)

section
def space (B : IntervalBackground) (t : ℝ) := (law B t).map Prod.fst

variable (ht : t ∈ Icc 0 B.T)

include ht in
lemma prob : IsProbabilityMeasure (law B t) := B.hf_prob _ ht

include ht in
lemma space_prob : IsProbabilityMeasure (space B t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr (prob ht)

include ht in
lemma twin_prob : IsProbabilityMeasure (twin B t) := by
  have := prob ht
  unfold twin
  infer_instance

def densityCap (B : IntervalBackground) := spatialMarginalBound B.toVlasovBackground

lemma cap_nn (B : IntervalBackground) : 0 ≤ densityCap B := spatialMarginalBound_nonneg _

include ht in
lemma space_le : space B t ≤ ENNReal.ofReal (densityCap B) • volume := by
  apply Measure.le_iff.mpr
  intro E m
  rw [space,Measure.map_apply measurable_fst m,smul_apply,smul_eq_mul]
  have e : (Prod.fst : PhasePoint → R3) ⁻¹' E = E ×ˢ (univ : Set R3) := by ext;simp
  rw [e]
  exact phaseDensity_marginal_le _ ht m

include ht in
lemma sub_le (x : R3) :
    (space B t).map (fun y => x-y) ≤ ENNReal.ofReal (densityCap B) • volume := by
  let m : Measurable (fun y => x-y) := measurable_const.sub measurable_id
  apply Measure.le_iff.mpr
  intro E h
  rw [Measure.map_apply m h]
  apply (space_le ht _).trans
  rw [smul_apply,smul_apply,←Measure.map_apply m h,(Measure.measurePreserving_sub_left volume x).map_eq]

def momentCap (B : IntervalBackground) (p : ℝ) :=
  1 + densityCap B * ∫ x, localPower p x

lemma cap_one (B : IntervalBackground) (p : ℝ) : 1 ≤ momentCap B p :=
  le_add_of_nonneg_right (mul_nonneg (cap_nn B) (integral_nonneg (local_nn _)))
end

lemma per_site (ht : t ∈ Icc 0 B.T) (hp : 0 < p) (h : p < 3) (z : PhasePoint) :
    Integrable (fun w => pairMoment p (z,w)) (law B t) ∧
    (∫ w, pairMoment p (z,w) ∂law B t) ≤ momentCap B p := by
  have := prob ht
  let f (w : PhasePoint) := z.1-w.1
  have e : MeasurePreserving f (law B t) ((space B t).map (fun w => z.1-w)) :=
    ⟨measurable_const.sub measurable_fst,
      (Measure.map_map (measurable_const.sub measurable_id) measurable_fst).symm⟩
  have g := (local_int h).smul_measure (c:=ENNReal.ofReal (densityCap B)) ENNReal.ofReal_ne_top
  have i := (e.integrable_comp (local_meas p).aestronglyMeasurable).mpr
    (g.mono_measure (sub_le ht z.1))
  have a (w : PhasePoint) : pairMoment p (z,w) ≤ 1 + localPower p (f w) := by
    unfold pairMoment pe
    rw [Real.inv_rpow (norm_nonneg _),←Real.rpow_neg (norm_nonneg _)]
    exact power_split hp _
  have d : Integrable (fun w => pairMoment p (z,w)) (law B t) :=
    ((integrable_const (1:ℝ)).add i).mono'
      ((pair_meas _).comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun w => (Real.norm_of_nonneg (pair_nn ..)).le.trans (a w))
  refine ⟨d,(integral_mono d ((integrable_const (1:ℝ)).add i) a).trans ?_⟩
  rw [integral_add' (integrable_const _) i,integral_const,probReal_univ,one_smul]
  apply add_le_add_right
  apply le_trans (moved e (local_meas p)).le
  apply (integral_mono_measure (sub_le ht z.1) (Eventually.of_forall (local_nn _)) g).trans_eq
  rw [integral_smul_measure,ENNReal.toReal_ofReal (cap_nn B),smul_eq_mul]

theorem moment (ht : t ∈ Icc 0 B.T) (hp : 0 < p) (h : p < 3) :
    Integrable (pairMoment p) (twin B t) ∧
    (∫ q, pairMoment p q ∂twin B t) ≤ momentCap B p := by
  have := prob ht
  let f z := ∫ w, pairMoment p (z,w) ∂law B t
  have g := per_site ht hp h
  have nf (z) : 0 ≤ f z := integral_nonneg fun _ => pair_nn ..
  have i : Integrable f (law B t) := Integrable.of_bound
    (pair_meas p).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (momentCap B p) (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (nf z)).le.trans (g z).2)
  have j : Integrable (pairMoment p) (twin B t) := by
    refine (integrable_prod_iff (pair_meas _).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (g z).1,?_⟩
    simp only [Real.norm_of_nonneg (pair_nn ..)]
    exact i
  refine ⟨j,?_⟩
  unfold twin
  rw [integral_prod _ j]
  simpa using integral_mono i (integrable_const (momentCap B p)) (fun z => (g z).2)

def density (B : IntervalBackground) (t : ℝ) (x : R3) := ∫ v, B.f t (x,v)

lemma density_meas (B : IntervalBackground) (t : ℝ) : Measurable (density B t) :=
  (B.hf_meas t).stronglyMeasurable.integral_prod_right'.measurable

lemma density_nn (ht : t ∈ Icc 0 B.T) (x : R3) : 0 ≤ density B t x :=
  integral_nonneg (fun _ => B.hf_nonneg _ ht _)

lemma fibre_int (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun v => B.f t (x,v)) := by
  have h : Integrable ((Metric.closedBall (0:R3) B.C0).indicator (fun _ => B.Cf)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine h.mono' ((B.hf_meas t).comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (B.hf_nonneg _ ht _)]
  by_cases hv : B.f t (x,v) = 0
  · rw [hv];exact indicator_nonneg (fun _ _ => B.hCf.le) v
  have b : v ∈ Metric.closedBall (0:R3) B.C0 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have q : ‖x‖ + ‖v‖ ≤ B.C0 := B.hf_support t ht (x,v) hv
    linarith [norm_nonneg x]
  rw [indicator_of_mem b]
  exact B.hf_bound _ ht _

lemma spatial_density (ht : t ∈ Icc 0 B.T) :
    space B t = volume.withDensity (fun x => ENNReal.ofReal (density B t x)) := by
  ext E h
  rw [space,Measure.map_apply measurable_fst h,law,phaseDensity,
    withDensity_apply _ (measurable_fst h),withDensity_apply _ h]
  have e : (Prod.fst : PhasePoint → R3) ⁻¹' E = E ×ˢ (univ : Set R3) := by ext;simp
  rw [e,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ (B.hf_meas t).ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => (ofReal_integral_eq_lintegral_ofReal (fibre_int ht x)
    (Eventually.of_forall fun v => B.hf_nonneg _ ht (x,v))).symm

lemma kinetic_continuum (ht : t ∈ Icc 0 B.T) :
    kinF B t = (1/2:ℝ)*∫ z : PhasePoint, ‖z.2‖^2*B.f t z := by
  rw [kinF,law,phaseDensity,integral_withDensity_eq_integral_toReal_smul
    (B.hf_meas t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul,ENNReal.toReal_ofReal (B.hf_nonneg _ ht z),ke]
  ring

lemma potential_continuum (ht : t ∈ Icc 0 B.T) :
    potF B t = (1/2:ℝ)*∫ q : R3 × R3, density B t q.1*density B t q.2/‖q.1-q.2‖ := by
  have := prob ht
  let u : PhasePoint → R3 := Prod.fst
  have e : MeasurePreserving u (law B t) (space B t) := ⟨measurable_fst,rfl⟩
  have b := moved (e.prod e)
    (show Measurable (fun z : R3 × R3 => ‖z.1-z.2‖⁻¹) by fun_prop)
  change (∫ q, pe q.1 q.2 ∂twin B t) = _ at b
  have m := (density_meas B t).ennreal_ofReal
  have mp : Measurable (fun z : R3 × R3 =>
      ENNReal.ofReal (density B t z.1) * ENNReal.ofReal (density B t z.2)) :=
    (m.comp measurable_fst).mul (m.comp measurable_snd)
  rw [potF,b,spatial_density ht,prod_withDensity m m,← Measure.volume_eq_prod,
    integral_withDensity_eq_integral_toReal_smul mp
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (density_nn ht _),smul_eq_mul,div_eq_mul_inv]

def fieldPower (B : IntervalBackground) (t : ℝ) (z : PhasePoint) :=
  ⟪z.2,B.E t z.1⟫

lemma field_eq (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    Integrable (fun w => coulombK (z.1-w.1)) (law B t) ∧
    (∫ w, coulombK (z.1-w.1) ∂law B t) = B.E t z.1 := by
  constructor
  · refine (per_site ht (p:=2) (by norm_num) (by norm_num) z).1.mono'
      (Background.km.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun w => (force_eq z w).le)
  rw [law,phaseDensity,integral_withDensity_eq_integral_toReal_smul
    (B.hf_meas t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _)]
  exact (B.hE_self _ ht _).2.symm

lemma work_bd (hz : ‖q.1‖ ≤ B.C0) : ‖work q‖ ≤ B.C0 * pairMoment 2 q := by
  apply (norm_inner_le_norm _ _).trans
  rw [force_eq q.1 q.2]
  exact mul_le_mul_of_nonneg_right ((norm_snd_le q.1).trans hz) (pair_nn ..)

lemma work_int (ht : t ∈ Icc 0 B.T) : Integrable work (twin B t) := by
  have h := (moment ht (p:=2) (by norm_num) (by norm_num)).1
  apply (h.const_mul B.C0).mono' work_m.aestronglyMeasurable
  have l : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0 := supports ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae l] with q hq
  exact work_bd hq

lemma work_eq (ht : t ∈ Icc 0 B.T) :
    (∫ q, work q ∂twin B t) = ∫ z, fieldPower B t z ∂law B t := by
  have := prob ht
  rw [twin,integral_prod _ (work_int ht)]
  apply integral_congr_ae
  filter_upwards with z
  have e := field_eq ht z
  exact (integral_inner (𝕜:=ℝ) e.1 z.2).trans (congrArg (inner ℝ z.2) e.2)

lemma loss_int (ht : t ∈ Icc 0 B.T) : Integrable loss (twin B t) := by
  have := prob ht
  have v := work_int ht
  exact (v.add (v.swap)).neg.congr (Eventually.of_forall fun q => (loss_eq q).symm)

lemma loss_eq_field (ht : t ∈ Icc 0 B.T) :
    (∫ q, loss q ∂twin B t) = -2*(∫ z, fieldPower B t z ∂law B t) := by
  have := prob ht
  simp_rw [loss_eq]
  rw [integral_neg,integral_add (work_int ht)
    (show Integrable (fun q => work q.swap) (twin B t) from (work_int ht).swap),
    ← work_eq ht,twin,integral_prod_swap]
  ring

lemma origin (B : IntervalBackground) : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩

lemma law_flow (ht : t ∈ Icc 0 B.T) : MeasurePreserving (B.Φ t) (law B 0) (law B t) :=
  ⟨B.hΦ_meas t,B.hΦ_transport _ ht⟩

def duo (B : IntervalBackground) (t : ℝ) := Prod.map (B.Φ t) (B.Φ t)

lemma twin_flow (ht : t ∈ Icc 0 B.T) : MeasurePreserving (duo B t) (twin B 0) (twin B t) := by
  have := prob (origin B)
  exact (law_flow ht).prod (law_flow ht)

lemma pair_apart (ht : t ∈ Icc 0 B.T) : ∀ᵐ q ∂twin B t, ‖q.1.1-q.2.1‖ ≠ 0 := by
  have := prob ht
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_setOfPred.mpr (by fun_prop))).mpr
  refine Eventually.of_forall fun z => ?_
  have a : (space B t) {z.1} = 0 := by
    apply le_antisymm _ bot_le
    apply (space_le ht _).trans
    simp
  rw [space,Measure.map_apply measurable_fst (measurableSet_singleton _)] at a
  rw [ae_iff]
  exact measure_mono_null (fun w h => (sub_eq_zero.mp (norm_eq_zero.mp (not_not.mp h))).symm) a

lemma loss_bound (ht : t ∈ Icc 0 B.T) :
    (∫ q, ‖loss q‖ ∂twin B t) ≤ 2*(B.C0*momentCap B 2) := by
  have := prob ht
  have i := work_int ht
  obtain ⟨h,b⟩ := moment ht (p:=2) (by norm_num) (by norm_num)
  have w : (∫ q, ‖work q‖ ∂twin B t) ≤ B.C0*momentCap B 2 := by
    apply (integral_mono_ae i.norm (h.const_mul B.C0) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left b (zero_le_one.trans B.hC0)
    have l : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0 := supports ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae l] with q hq
    exact work_bd hq
  have is : Integrable (fun q => ‖work q.swap‖) (twin B t) := i.swap.norm
  have z : (∫ q, ‖work q.swap‖ ∂twin B t) = ∫ q, ‖work q‖ ∂twin B t :=
    integral_prod_swap (fun q => ‖work q‖)
  apply (integral_mono (loss_int ht).norm (i.norm.add is) ?_).trans
  · rw [integral_add' i.norm is,z,two_mul]
    exact add_le_add w w
  intro q
  simp only [loss_eq,norm_neg]
  exact norm_add_le _ _

def forceLoss (B : IntervalBackground) (u : ℝ) (q : DoublePhase) := loss (duo B u q)

lemma forceLoss_m (B : IntervalBackground) : Measurable (uncurry (forceLoss B)) :=
  loss_m.comp ((B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.snd)))

lemma power_integrable (ht : t ∈ Icc 0 B.T) :
    Integrable (uncurry (forceLoss B)) ((volume.restrict (Icc 0 t)).prod (twin B 0)) := by
  have := twin_prob (origin B)
  apply over_time (forceLoss_m B) _ (C:=2*(B.C0*momentCap B 2))
  · intro u hu
    have g : u ∈ Icc 0 B.T := ⟨hu.1,hu.2.trans ht.2⟩
    exact (moved (twin_flow g) loss_m.norm).le.trans (loss_bound g)
  intro u hu
  have g : u ∈ Icc 0 B.T := ⟨hu.1,hu.2.trans ht.2⟩
  exact ((twin_flow g).integrable_comp loss_m.aestronglyMeasurable).mpr (loss_int g)

lemma pe_int (ht : t ∈ Icc 0 B.T) : Integrable (uncurry pe) (twin B t) := by
  rw [show uncurry pe = pairMoment 1 by funext q; exact (Real.rpow_one _).symm]
  exact (moment ht (p:=1) (by norm_num) (by norm_num)).1

lemma particle_pos_deriv (G : FlowData a T) (z : PhasePoint) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => (G.Φ u z).1) (G.Φ t z).2 t :=
  (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _ (G.velocity z ht)

lemma potential_path (G : FlowData a T) (ht : t ∈ Icc 0 T)
    (hq : ‖q.1.1-q.2.1‖ ≠ 0)
    (h : IntervalIntegrable (fun u => forceLoss G.extended u q) volume 0 t) :
    pe (G.Φ t q.1) (G.Φ t q.2) - pe q.1 q.2 =
      ∫ u in (0:ℝ)..t, forceLoss G.extended u q := by
  let d (u : ℝ) := (G.Φ u q.1).1 - (G.Φ u q.2).1
  have e : d 0 = q.1.1-q.2.1 := by
    have z (x) : G.Φ 0 x = x := (G.eval G.origin x).trans (G.U.initial G.origin x)
    simp [d,z]
  have v : Continuous d := (G.curve q.1).fst.sub (G.curve q.2).fst
  have a := reciprocal_FTC ht.1 v.norm.continuousOn (by rwa [e]) h (by
    intro u hu ne
    have l : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans_le ht.2⟩
    exact reciprocal ((particle_pos_deriv G q.1 l).sub (particle_pos_deriv G q.2 l)) ne)
  rw [e] at a
  exact a

def powerF (B : IntervalBackground) (t : ℝ) := ∫ z, fieldPower B t z ∂law B t

lemma potential_step (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    potF G.extended t - potF G.extended 0 = -(∫ u in Icc 0 t, powerF G.extended u) := by
  let B := G.extended
  have j := power_integrable (B:=B) ht
  have := twin_prob (origin B)
  have p : (∫ q, pe q.1 q.2 ∂twin B t) - (∫ q, pe q.1 q.2 ∂twin B 0) =
      ∫ s in Icc 0 t, -2*powerF B s := by
    have m := twin_flow (B:=B) ht
    have i := (m.integrable_comp pe_meas.aestronglyMeasurable).mpr (pe_int ht)
    refine Eq.trans ?_ (Eq.trans (interchange ht.1 j) ?_)
    · change (∫ q, uncurry pe q ∂twin B t) - _ = _
      rw [←moved m pe_meas,←integral_sub]
      · apply integral_congr_ae
        filter_upwards [pair_apart (origin B),j.prod_left_ae] with q hq h
        exact potential_path G ht hq ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr h)
      · exact i
      exact pe_int (origin B)
    exact setIntegral_congr_fun measurableSet_Icc fun u hu =>
      (moved (twin_flow (B:=B) (t:=u) ⟨hu.1,hu.2.trans ht.2⟩) loss_m).trans
        (loss_eq_field ⟨hu.1,hu.2.trans ht.2⟩)
  rw [integral_const_mul] at p
  unfold potF
  rw [←mul_sub,p]
  ring

def refKin (B : IntervalBackground) (t : ℝ) (z : PhasePoint) := ke (B.Φ t z)

def refPower (B : IntervalBackground) (t : ℝ) (z : PhasePoint) := fieldPower B t (B.Φ t z)

lemma power_m (G : FlowData a T) : Measurable (uncurry (refPower G.extended)) := by
  have m := G.extended.hΦ_joint
  have e : Measurable (uncurry G.extended.E) := G.field.measurable_value
  exact m.snd.inner (e.comp (measurable_fst.prodMk m.fst))

lemma kin_m (B : IntervalBackground) : Measurable (uncurry (refKin B)) :=
  ke_m.comp B.hΦ_joint

lemma field_bound (h : ‖z‖ ≤ B.C0) (t : ℝ) :
    |fieldPower B t z| ≤ B.C0*B.Emax :=
  (abs_real_inner_le_norm ..).trans
    (mul_le_mul ((norm_snd_le z).trans h) (B.hE_bound_global _ _) (norm_nonneg _)
      (zero_le_one.trans B.hC0))

lemma kin_law (ht : t ∈ Icc 0 B.T) : Integrable ke (law B t) := by
  have := prob ht
  exact Integrable.of_bound ke_m.aestronglyMeasurable ((1/2:ℝ)*B.C0^2)
    ((supports ht : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0).mono fun z h => (Real.norm_eq_abs _).le.trans (ke_bound h))

lemma ref_int (ht : t ∈ Icc 0 B.T) : Integrable (refKin B t) (law B 0) :=
  ((law_flow ht).integrable_comp ke_m.aestronglyMeasurable).mpr (kin_law ht)

lemma power_fibre (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    Integrable (refPower G.extended t) (law G.extended 0) := by
  let B := G.extended
  have := prob (origin B)
  apply Integrable.of_bound ((power_m G).comp measurable_prodMk_left).aestronglyMeasurable
    (B.C0*B.Emax)
  exact (flow_ae (B:=B) ht).mono fun z h =>
    (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h t)

lemma power_int (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    Integrable (uncurry (refPower G.extended))
      ((volume.restrict (Icc 0 t)).prod (law G.extended 0)) := by
  let B := G.extended
  have := prob (origin B)
  have z (u) (hu : u ∈ Icc 0 t) : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  apply over_time (power_m G) (fun u hu => power_fibre G (z u hu)) (C:=B.C0*B.Emax)
  intro u hu
  refine (integral_mono_ae (power_fibre G (z u hu)).norm (integrable_const (B.C0*B.Emax))
    ?_).trans_eq (by simp)
  exact (flow_ae (B:=B) (z u hu)).mono fun _ h =>
    (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h u)

lemma kinetic_path (G : FlowData a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    refKin G.extended t z - ke z = ∫ u in (0:ℝ)..t, refPower G.extended u z := by
  have e : refKin G.extended 0 z = ke z :=
    congrArg ke ((G.eval G.origin z).trans (G.U.initial G.origin z))
  have g (u) (hu : u ∈ Icc 0 t) : refPower G.extended u z = ⟪(G.Φ u z).2,G.E u (G.Φ u z).1⟫ :=
    congrArg (inner ℝ _) (G.e_eq ⟨hu.1,hu.2.trans ht.2⟩ _)
  have c : ContinuousOn (fun u => refPower G.extended u z) (Icc 0 t) :=
    (G.tangent z).fst.inner (G.tangent z).snd |>.mono (Icc_subset_Icc_right ht.2)
      |>.congr g
  rw [←e]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (show ContinuousOn (fun s => ke (G.Φ s z)) (Icc 0 t) from
      ((continuous_const.mul ((G.curve z).snd.norm.pow 2)).continuousOn)) ?_
    (c.intervalIntegrable_of_Icc ht.1)
  intro u hu
  rw [g u (Ioo_subset_Icc_self hu)]
  exact Anchor.kinetic ((ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _
    (G.velocity z ⟨hu.1,hu.2.trans_le ht.2⟩))

lemma power_of_measurable (B : IntervalBackground) (ht : t ∈ Icc 0 B.T)
    (e : Measurable (uncurry B.E)) :
    (∫ z, refPower B t z ∂law B 0) = powerF B t := by
  have m : Measurable (fieldPower B t) :=
    measurable_snd.inner (e.comp (measurable_const.prodMk measurable_fst))
  exact moved (law_flow (B:=B) ht) m

lemma power_expected (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    (∫ z, refPower G.extended t z ∂law G.extended 0) = powerF G.extended t :=
  power_of_measurable G.extended ht G.field.measurable_value

lemma kin_expected (ht : t ∈ Icc 0 B.T) :
    (∫ z, refKin B t z ∂law B 0) = kinF B t := moved (law_flow ht) ke_m

lemma kinetic_step (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    kinF G.extended t - kinF G.extended 0 = ∫ u in Icc 0 t, powerF G.extended u := by
  let B := G.extended
  have := prob (origin B)
  rw [←kin_expected (B:=B) ht]
  change (∫ z, refKin B t z ∂law B 0) - (∫ z, ke z ∂law B 0) = _
  rw [←integral_sub (ref_int (B:=B) ht) (kin_law (origin B))]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall (kinetic_path G ht)))
    (Eq.trans (interchange ht.1 (power_int G ht)) ?_)
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu =>
    power_expected G ⟨hu.1,hu.2.trans ht.2⟩

theorem conservation (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    kinF G.extended t + potF G.extended t = kinF G.extended 0 + potF G.extended 0 := by
  linarith [kinetic_step G ht,potential_step G ht]

lemma kinF_nn (B : IntervalBackground) (t : ℝ) : 0 ≤ kinF B t :=
  integral_nonneg ke_nn

lemma potF_nn (B : IntervalBackground) (t : ℝ) : 0 ≤ potF B t :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => pe_nn ..)

lemma kinF_cont (G : FlowData a T) :
    ContinuousOn (kinF G.extended) (Icc 0 T) := by
  let B := G.extended
  have := prob (origin B)
  have h := (power_int G (right_mem_Icc.mpr G.origin.2)).integral_prod_left
  let f (t : ℝ) := ∫ z, refPower B t z ∂law B 0
  have i : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.origin.2).mpr h
  have c := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le G.origin.2] at c
  apply (c.add (continuousOn_const (c:=kinF B 0))).congr
  intro t ht
  change kinF G.extended t = (∫ u in (0:ℝ)..t, f u) + kinF G.extended 0
  apply sub_eq_iff_eq_add.mp
  rw [kinetic_step G ht,intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu =>
    (power_expected G ⟨hu.1,hu.2.trans ht.2⟩).symm

lemma potF_cont (G : FlowData a T) :
    ContinuousOn (potF G.extended) (Icc 0 T) := by
  let B := G.extended
  apply ((continuousOn_const (c:=kinF B 0 + potF B 0)).sub (kinF_cont G)).congr
  exact fun _ ht => eq_sub_of_add_eq' (conservation G ht)

lemma power_cont (G : FlowData a T) (z : PhasePoint) :
    ContinuousOn (fun t => refPower G.extended t z) (Icc 0 T) :=
  ((G.tangent z).fst.inner (G.tangent z).snd).congr fun _ h =>
    congrArg (inner ℝ _) (G.e_eq h _)

lemma powerF_cont (G : FlowData a T) :
    ContinuousOn (powerF G.extended) (Icc 0 T) := by
  let B := G.extended
  have := prob (origin B)
  have c : ContinuousOn (fun t => ∫ z, refPower B t z ∂law B 0) (Icc 0 T) := by
    apply continuousOn_of_dominated (F:=refPower B)
      (fun _ ht => (power_fibre G ht).aestronglyMeasurable) _
      (integrable_const (B.C0*B.Emax)) (Eventually.of_forall (power_cont G))
    exact fun u hu => (flow_ae (B:=B) hu).mono fun _ h =>
      (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h u)
  exact c.congr fun _ ht => (power_expected G ht).symm

lemma derivatives (G : FlowData a T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (kinF G.extended) (powerF G.extended t) t ∧
    HasDerivAt (potF G.extended) (-powerF G.extended t) t := by
  have m : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hi := (powerF_cont G).integrableOn_Icc (μ:=volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable m
  have d := intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc G.origin (Ioo_subset_Icc_self ht))).intervalIntegrable
    hm ((powerF_cont G).continuousAt m)
  constructor
  · apply (d.add_const (kinF G.extended 0)).congr_of_eventuallyEq
    filter_upwards [m] with u hu
    rw [intervalIntegral.integral_of_le hu.1,←integral_Icc_eq_integral_Ioc]
    exact sub_eq_iff_eq_add.mp (kinetic_step G hu)
  apply (d.neg.add_const (potF G.extended 0)).congr_of_eventuallyEq
  filter_upwards [m] with u hu
  simp only [Pi.neg_apply,intervalIntegral.integral_of_le hu.1,←integral_Icc_eq_integral_Ioc]
  exact sub_eq_iff_eq_add.mp (potential_step G hu)

def current (B : IntervalBackground) (t : ℝ) (x : R3) := ∫ v : R3, B.f t (x,v) • v

lemma current_int (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun v : R3 => B.f t (x,v) • v) := by
  refine ((fibre_int ht x).mul_const B.C0).mono'
    (((B.hf_meas t).comp measurable_prodMk_left).smul measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  by_cases h : B.f t (x,v) = 0
  · simp [h]
  have b : ‖x‖+‖v‖ ≤ B.C0 := B.hf_support t ht (x,v) h
  rw [norm_smul,Real.norm_of_nonneg (B.hf_nonneg _ ht _)]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (B.hf_nonneg _ ht _)

lemma field_integral (G : FlowData a T) (ht : t ∈ Icc 0 T) :
    powerF G.extended t = ∫ x, ⟪G.extended.E t x,current G.extended t x⟫ := by
  let B := G.extended
  have e : Measurable (uncurry B.E) := G.field.measurable_value
  have m : Measurable (fieldPower B t) :=
    measurable_snd.inner (e.comp (measurable_const.prodMk measurable_fst))
  have i : Integrable (fieldPower B t) (law B t) :=
    ((law_flow (B:=B) ht).integrable_comp m.aestronglyMeasurable).mp (power_fibre G ht)
  have d := (B.hf_meas t).ennreal_ofReal
  have v := (integrable_withDensity_iff_integrable_smul' d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp i
  change (∫ z, fieldPower B t z ∂law B t) = _
  rw [law,phaseDensity,integral_withDensity_eq_integral_toReal_smul d
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),Measure.volume_eq_prod,integral_prod _ v]
  apply integral_congr_ae
  filter_upwards with x
  change _ = ⟪B.E t x,∫ y : R3, B.f t (x,y) • y⟫
  rw [←integral_inner (current_int (B:=B) ht x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _),smul_eq_mul,real_inner_smul_right,
    fieldPower,real_inner_comm]

end CoulombR12.Energy
end
