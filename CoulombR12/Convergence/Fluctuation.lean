import CoulombR12.Convergence.EnergyLaw

/-! Time-uniform continuum fluctuations and rates for both energies. -/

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

section
open ProbabilityTheory
variable {e f : Edge n}

lemma pair_pick (B : IntervalBackground) (ne : e.1 ≠ e.2) :
    MeasurePreserving (ends e) (samples B (Fin n)) (twin B 0) := by
  have := prob (origin B)
  exact pick_two (law B 0) ne

lemma link_moment (B : IntervalBackground) (e : Edge n) (p0 : 0 < p) (p3 : p < 3) :
    Integrable (fun x => link e x ^ p) (samples B (Fin n)) ∧
    (∫ x, link e x ^ p ∂samples B (Fin n)) ≤ momentCap B p := by
  by_cases a : e.1 = e.2
  · simp only [diag _ _ a,Real.zero_rpow p0.ne',integral_zero]
    exact ⟨integrable_const _,zero_le_one.trans (cap_one _ _)⟩
  have m := pair_pick B a
  obtain ⟨h,b⟩ := moment (origin B) p0 p3
  exact ⟨(m.integrable_comp (pair_meas _).aestronglyMeasurable).mpr h,
    (moved m (pair_meas p)).le.trans b⟩

lemma link_l2 (B : IntervalBackground) (e : Edge n) :
    MemLp (link e) 2 (samples B (Fin n)) ∧ variance (link e) (samples B (Fin n)) ≤ momentCap B 2 := by
  have k := link_moment B e (p:=2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at k
  exact ⟨(memLp_two_iff_integrable_sq (link_m e).aestronglyMeasurable).mpr k.1,
    (variance_le_expectation_sq (link_m e).aestronglyMeasurable).trans k.2⟩
end

section
open ProbabilityTheory
variable {e f : Edge n}

lemma cov_le (B : IntervalBackground) (e f : Edge n) :
    covariance (link e) (link f) (samples B (Fin n)) ≤ shared e f * momentCap B 2 := by
  have b := (cap_one B 2)
  by_cases h : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
  · obtain ⟨a,c,d,l⟩ := h
    have ind : IndepFun (link e) (link f) (samples B (Fin n)) := by
      have v := (trial B n).hZ_iIndep
      exact (v.indepFun_prodMk_prodMk (trial B n).hZ_meas e.1 e.2 f.1 f.2 a c d l).comp
        pe_meas pe_meas
    rw [ind.covariance_eq_zero (link_l2 B e).1 (link_l2 B f).1]
    simp [shared,same,a.symm,c.symm,d.symm,l.symm]
  have s : 1 ≤ shared e f := by
    unfold shared same
    split_ifs <;> norm_num
    grind
  obtain ⟨a,va⟩ := link_l2 B e
  obtain ⟨c,vc⟩ := link_l2 B f
  have w := variance_nonneg (link e-link f) (samples B (Fin n))
  rw [variance_sub a c] at w
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans b) s)
  linarith

lemma variance_links (B : IntervalBackground) (n : ℕ) :
    variance (∑ e : Edge n, link e) (samples B (Fin n)) ≤
      4*(n:ℝ)^3*momentCap B 2 := by
  rw [variance_sum (fun i => (link_l2 B i).1)]
  apply (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum fun f _ => cov_le B e f)).trans_eq
  simp_rw [←Finset.sum_mul,shared_sum]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring
end

section
open ProbabilityTheory
variable {e f : Edge n}

lemma pot_l2 (B : IntervalBackground) (n : ℕ) :
    MemLp pot 2 (samples B (Fin n)) := by
  rw [pot_scaled n]
  exact (memLp_finsetSum' Finset.univ (fun i _ => (link_l2 B i).1)).const_mul _

theorem pot_var (B : IntervalBackground) (n : ℕ) :
    variance pot (samples B (Fin n)) ≤ momentCap B 2 / n := by
  rw [pot_scaled n,variance_const_mul]
  apply (mul_le_mul_of_nonneg_left (variance_links B n) (sq_nonneg _)).trans_eq
  by_cases h : (n:ℝ) = 0
  · simp [h]
  field_simp
  norm_num

lemma link_mean (B : IntervalBackground) (e : Edge n) :
    (∫ x, link e x ∂samples B (Fin n)) =
      2*potF B 0 - same e.1 e.2*(2*potF B 0) := by
  by_cases h : e.1 = e.2
  · simp [diag _ _ h,same,h]
  have m := moved (pair_pick B h) pe_meas
  rw [same,ite_eq_right (Ne.symm h),zero_mul,sub_zero,potF,←mul_assoc]
  norm_num
  exact m

theorem pot_expectation (B : IntervalBackground) (n : ℕ) [NeZero n] :
    (∫ x, pot x ∂samples B (Fin n)) = potF B 0 - potF B 0/n := by
  rw [pot_scaled n,integral_const_mul]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => (link_l2 B i).1.integrable (by norm_num)]
  simp_rw [link_mean]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_mul]
  simp [same]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
end

lemma interval_mass (B : IntervalBackground) :
    (volume.restrict (Icc 0 B.T)).real univ ≤ 1 := by
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Icc,sub_zero]
  exact max_le B.hT_le_one zero_le_one

section
open ProbabilityTheory
def fluct (B : IntervalBackground) (x : State n) (t : ℝ) :=
  mean (refKin B t) x - kinF B t

def worst (B : IntervalBackground) (x : State n) :=
  bulkSupOn (fun t => |fluct B x t|) B.T

def slope (B : IntervalBackground) (t : ℝ) (x : State n) :=
  mean (refPower B t) x - ∫ z, refPower B t z ∂law B 0

lemma slope_eq (G : FlowData a T) (ht : t ∈ Icc 0 T) (x : State n) :
    slope G.extended t x = mean (refPower G.extended t) x - powerF G.extended t :=
  congrArg (mean (refPower G.extended t) x - ·) (power_expected G ht)

lemma slope_m (G : FlowData a T) (n : ℕ) :
    Measurable (uncurry (slope (n:=n) G.extended)) := by
  have := prob (origin G.extended)
  exact center_m (power_m G) (law G.extended 0) n

lemma slope_cont (G : FlowData a T) (x : State n) :
    ContinuousOn (fun t => slope G.extended t x) (Icc 0 T) := by
  have c : ContinuousOn (fun t => mean (refPower G.extended t) x) (Icc 0 T) :=
    (continuousOn_finsetSum _ fun i _ => power_cont G (x i)).div_const _
  exact (c.sub (powerF_cont G)).congr fun t ht => slope_eq G ht x

lemma fluct_cont (G : FlowData a T) (x : State n) :
    ContinuousOn (fluct G.extended x) (Icc 0 T) := by
  have c (i : Fin n) : Continuous (fun t => ke (G.Φ t (x i))) :=
    continuous_const.mul ((G.curve _).snd.norm.pow 2)
  have v : Continuous (fun t => mean (refKin G.extended t) x) :=
    (continuous_finsetSum _ fun i _ => c i).div_const _
  exact v.continuousOn.sub (kinF_cont G)

lemma worst_m (G : FlowData a T) (n : ℕ) :
    Measurable (worst (n:=n) G.extended) := by
  apply sup_meas (F:=fun x t => |fluct G.extended x t|)
  · intro t _
    have c (i : Fin n) : Continuous (fun x : State n => refKin G.extended t (x i)) := by
      have u : Continuous (fun x : State n => x i) := continuous_apply _
      have a := G.joint.comp ((continuous_const (y:=t)).prodMk u)
      exact continuous_const.mul (a.snd.norm.pow 2)
    exact (((continuous_finsetSum _ fun i _ => c i).div_const _).sub continuous_const).abs
  intro x
  exact isCompact_Icc.bddAbove_image (fluct_cont G x).abs

lemma worst_nn (G : FlowData a T) (x : State n) : 0 ≤ worst G.extended x :=
  (abs_nonneg _).trans (at_le_sup (fluct_cont G x).abs G.origin)
end

lemma ref_zero (G : FlowData a T) (z : PhasePoint) : refKin G.extended 0 z = ke z :=
  congrArg ke ((G.eval G.origin z).trans (G.U.initial G.origin z))

lemma along (G : FlowData a T) (x : State n) (ht : t ∈ Icc 0 T) :
    mean (refKin G.extended t) x - mean (refKin G.extended 0) x =
      ∫ u in Icc 0 t, mean (refPower G.extended u) x := by
  have i (j : Fin n) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun u => refPower G.extended u (x j)) (Icc 0 t) :=
    ((power_cont G _).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  unfold mean
  rw [integral_div,integral_finsetSum _ i,←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [ref_zero,kinetic_path G ht,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]

lemma fluct_path (G : FlowData a T) (x : State n) (ht : t ∈ Icc 0 T) :
    fluct G.extended x t - fluct G.extended x 0 = ∫ u in Icc 0 t, slope G.extended u x := by
  let B := G.extended
  have i : ContinuousOn (fun u => mean (refPower B u) x) (Icc 0 t) :=
    (continuousOn_finsetSum _ fun j _ => (power_cont G (x j)).mono
      (Icc_subset_Icc_right ht.2)).div_const _
  have e : (∫ u in Icc 0 t, slope B u x) =
      ∫ u in Icc 0 t, mean (refPower B u) x - powerF B u :=
    setIntegral_congr_fun measurableSet_Icc fun u hu => slope_eq G ⟨hu.1,hu.2.trans ht.2⟩ x
  rw [e,integral_sub i.integrableOn_Icc
    ((powerF_cont G).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc,
    ←along G x ht,←kinetic_step G ht]
  unfold fluct
  ring

def drift (B : IntervalBackground) (x : State n) := ∫ t in Icc 0 B.T, slope B t x ^ 2

lemma worst_le (G : FlowData a T) (x : State n) :
    worst G.extended x ≤ |fluct G.extended x 0| + ∫ t in Icc 0 T, |slope G.extended t x| := by
  apply CoulombR3.Section4.Energy.sup_le G.origin.2
  intro t ht
  have h := fluct_path G x ht
  rw [sub_eq_iff_eq_add'.mp h]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_set (slope_cont G x).abs.integrableOn_Icc
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hu => Icc_subset_Icc_right ht.2 hu)

lemma worst_sq (G : FlowData a T) (x : State n) :
    worst G.extended x ^ 2 ≤ 2 * (fluct G.extended x 0 ^ 2 + drift G.extended x) := by
  have h := square_integral (interval_mass G.extended) (slope_cont G x).abs.integrableOn_Icc
    ((slope_cont G x).abs.pow 2).integrableOn_Icc
  simp only [sq_abs] at h
  apply (pow_le_pow_left₀ (worst_nn G x) (worst_le G x) 2).trans
  unfold drift
  change (∫ t in Icc 0 T, |slope G.extended t x|) ^ 2 ≤
    ∫ t in Icc 0 T, slope G.extended t x ^ 2 at h
  change _ ≤ 2 * (fluct G.extended x 0 ^ 2 + ∫ t in Icc 0 T, slope G.extended t x ^ 2)
  nlinarith only [h, sq_abs (fluct G.extended x 0),
    sq_nonneg (|fluct G.extended x 0| - ∫ t in Icc 0 T, |slope G.extended t x|)]

section
open ProbabilityTheory
variable [NeZero n]

lemma fluct_zero (G : FlowData a T) (n : ℕ) [NeZero n] :
    Second (samples G.extended (Fin n)) (fun x => fluct G.extended x 0)
      (((1/2:ℝ)*G.extended.C0^2)^2/n) := by
  let B := G.extended
  have := prob (origin B)
  have e : refKin G.extended 0 = ke := funext (ref_zero G)
  unfold fluct
  rw [e]
  exact centered (μ:=law B 0) (n:=n) ke_m
    ((supports (origin B) : ∀ᵐ z ∂law B 0, ‖z‖ ≤ B.C0).mono fun _ h => ke_bound h)

lemma slope_second (G : FlowData a T) (n : ℕ) [NeZero n] (ht : t ∈ Icc 0 T) :
    Second (samples G.extended (Fin n)) (slope G.extended t)
      ((G.extended.C0*G.extended.Emax)^2/n) := by
  let B := G.extended
  have := prob (origin B)
  have m := time_fibre (power_m G) t
  exact centered (μ:=law B 0) (C:=B.C0*B.Emax) (n:=n) m
    ((flow_ae (B:=B) ht).mono fun _ h => field_bound (B:=B) h t)
end

section
open ProbabilityTheory
variable [NeZero n]

def fluctCap (B : IntervalBackground) :=
  2 * (((1/2:ℝ)*B.C0^2)^2 + (B.C0*B.Emax)^2)

theorem worst_second (G : FlowData a T) (n : ℕ) [NeZero n] :
    Second (samples G.extended (Fin n)) (worst G.extended) (fluctCap G.extended/n) := by
  let B := G.extended
  have h := averaged (slope_m G n) (fun _ ht => slope_second G n ht)
    (by positivity) (interval_mass B)
  rw [fluctCap,mul_div_assoc,add_div]
  exact (fluct_zero G n).dominated (g:=drift B) h.1 h.2 (worst_m G n) (worst_sq G)

theorem worst_high (G : FlowData a T) (h : 0 < 1+2*b) :
    High G.extended (fun n x => worst G.extended x ≤ (n:ℝ)^b) := by
  refine High.realBound (Decay.power (by unfold fluctCap; positivity : 0 ≤ fluctCap G.extended) h) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en
  have np : 0 < (n:ℝ) := by exact_mod_cast en
  let : NeZero n := ⟨en.ne'⟩
  exact ((worst_second G n).tail (show 0 < (n:ℝ)^b by positivity)).trans_eq
    (quotient_square np _ _)

lemma pot_high (B : IntervalBackground) (h : 0 < 1+2*b) :
    High B (fun n x => |pot x - (potF B 0 - potF B 0/n)| ≤ (n:ℝ)^b) := by
  have w := chebyshev (B:=B) (F:=fun _ => pot) (C:=momentCap B 2)
    (by simpa using (variance_nonneg _ _).trans (pot_var B 1)) h (Eventually.of_forall fun n => ⟨pot_l2 B n,pot_var B n⟩)
  apply w.mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en x hx
  let : NeZero n := ⟨en.ne'⟩
  exact (pot_expectation B n) ▸ hx
end

def inside (B : IntervalBackground) (x : State n) := ∀ i, B.f 0 (x i) ≠ 0

lemma inside_ae (B : IntervalBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), inside B x := by
  have := prob (origin B)
  apply sample_ae (μ:=law B 0) (p:=fun z => B.f 0 z ≠ 0)
  rw [ae_iff,law,phaseDensity]
  simp only [ne_eq,not_not]
  have m := measurableSet_eq_fun (B.hf_meas 0) (measurable_const (a:=(0:ℝ)))
  rw [withDensity_apply _ m]
  exact setLIntegral_eq_zero m fun z hz => ENNReal.ofReal_eq_zero.mpr (le_of_eq hz)

lemma ae_high {p : ∀ n, State n → Prop} (h : ∀ n, ∀ᵐ x ∂samples B (Fin n), p n x) :
    High B p := by
  refine ⟨0,1,le_rfl,one_pos,Eventually.of_forall fun n => ?_⟩
  exact (ae_iff.mp (h n)).le.trans bot_le

lemma inside_high (B : IntervalBackground) : High B fun _ => inside B :=
  ae_high (inside_ae B)

lemma transported (G : FlowData a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    G.extended.f t (G.extended.Φ t z) = G.extended.f 0 z := by
  change G.clippedDensity t (G.Φ t z) = G.clippedDensity 0 z
  rw [G.f_eq ht,G.f_eq G.origin,G.conserved z ht]

lemma inside.flow (h : inside G.extended x) (ht : t ∈ Icc 0 T) (i : Fin n) :
    ‖(G.extended.Φ t (x i)).1‖ + ‖(G.extended.Φ t (x i)).2‖ ≤ G.extended.C0 :=
  G.extended.hf_support t ht _ ((transported G ht _).trans_ne (h i))

lemma inside.base (h : inside B x) (i : Fin n) : ‖x i‖ ≤ B.C0 := by
  rw [Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (B.hf_support 0 (origin B) _ (h i))

lemma mean_move (h : Rates.Good G.extended C c ε x) (cp : 0 < C)
    (u : inside G.extended x) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T) :
    |kin (run x t) - mean (refKin G.extended t) x| ≤
      (C+G.extended.C0) * (n:ℝ)^(expo ε) := by
  let B := G.extended
  apply comparison (f:=fun i => ke (run x t i)) (g:=fun i => ke (B.Φ t (x i)))
    (e:=Rates.error B x) np (add_nonneg cp.le (zero_le_one.trans B.hC0)) (by positivity)
  · intro i
    apply ke_diff ((norm_snd_le _).trans (h.phase t ht i))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (u.flow ht i))
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (label_le h i ht)
  rw [←Real.rpow_mul_natCast np.le,show expo ε * (↑(2:ℕ):ℝ) = -1+ε by
    unfold expo; push_cast;ring]
  exact h.strong

def errors (B : IntervalBackground) (x : State n) (t : ℝ) :=
  |kin (run x t) - kinF B t| + |pot (run x t) - potF B t|

lemma errors_nn (B : IntervalBackground) (x : State n) (t : ℝ) : 0 ≤ errors B x t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma kinetic_rate (h : Rates.Good G.extended C c ε x) (cp : 0 < C)
    (u : inside G.extended x) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T)
    (f : worst G.extended x ≤ (n:ℝ)^expo ε) :
    |kin (run x t) - kinF G.extended t| ≤ (C+G.extended.C0+1) * (n:ℝ)^expo ε := by
  have a : |fluct G.extended x t| ≤ (n:ℝ)^expo ε :=
    (at_le_sup (fluct_cont G x).abs ht).trans f
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (mean (refKin G.extended t) x) _).trans
    (add_le_add (mean_move h cp u np ht) a)

lemma bias (np : 1 ≤ (n:ℝ)) (ep : 0 < ε)
    (p : |pot x - (potF B 0 - potF B 0/n)| ≤ (n:ℝ)^expo ε) :
    |pot x - potF B 0| ≤ (1+potF B 0)*(n:ℝ)^expo ε := by
  have d := Real.rpow_le_rpow_of_exponent_le np (show (-1:ℝ) ≤ expo ε by unfold expo;linarith)
  rw [Real.rpow_neg (by positivity),Real.rpow_one] at d
  apply (abs_sub_le _ (potF B 0-potF B 0/n) _).trans
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
    (div_nonneg (potF_nn _ _) (by positivity)),add_mul,one_mul,div_eq_mul_inv]
  exact add_le_add p (mul_le_mul_of_nonneg_left d (potF_nn ..))

lemma combined (h : Rates.Good G.extended C c ε x) (cp : 0 < C) (np : 1 ≤ (n:ℝ))
    (u : inside G.extended x) (ep : 0 < ε) (f : worst G.extended x ≤ (n:ℝ)^expo ε)
    (p : |pot x - (potF G.extended 0 - potF G.extended 0/n)| ≤ (n:ℝ)^expo ε)
    (ht : t ∈ Icc 0 T) :
    errors G.extended x t ≤ (3*(C+G.extended.C0+1)+(1+potF G.extended 0))*(n:ℝ)^expo ε := by
  have np' := zero_lt_one.trans_le np
  have k := kinetic_rate h cp u np' ht f
  have k₀ := kinetic_rate h cp u np' G.origin f
  rw [(run_spec np' h.init).1] at k₀
  have a := conserved np' h.init ht.1
  unfold CoulombR3.Section4.Energy.total at a
  have q := bias (B:=G.extended) np ep p
  have w := conservation G ht
  unfold errors
  have z : |pot (run x t) - potF G.extended t| ≤
      2*((C+G.extended.C0+1)*(n:ℝ)^expo ε)+(1+potF G.extended 0)*(n:ℝ)^expo ε := by
    rw [abs_le] at k k₀ q ⊢
    constructor <;> linarith
  linarith

/-- (energyrate), simultaneously at all times. -/
theorem energy_rate (G : FlowData a T) (h : High G.extended
    (fun _ => Rates.Good G.extended C c ε)) (cp : 0 < C) (ep : 0 < ε) :
    High G.extended (fun n x => ∀ t ∈ Icc 0 T, errors G.extended x t ≤
      (n:ℝ)^(-(1/2:ℝ)+ε)) := by
  have e : 0 < 1+2*expo ε := by unfold expo; linarith
  have g := absorb_power (3*(C+G.extended.C0+1)+(1+potF G.extended 0))
    (show expo ε < -(1/2:ℝ)+ε by unfold expo;linarith)
  apply ((h.both (inside_high _)).both ((worst_high G e).both (pot_high _ e))).mono
  filter_upwards [g,eventually_ge_atTop (1:ℕ)] with n b np x hx t ht
  exact (combined hx.1.1 cp (by exact_mod_cast np) hx.1.2 ep hx.2.1 hx.2.2 ht).trans b

end CoulombR12.Energy
end
