import CoulombR12.Convergence.Fluctuation

/-! Uniform integrability and convergence of the time supremum in Lᵖ for p < 3. -/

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
variable [NeZero n]

lemma edge_mean (B : IntervalBackground) (p1 : 1 ≤ p) (p3 : p < 3) (n : ℕ) [NeZero n] :
    Integrable (edgeMoment p) (samples B (Fin n)) ∧
    (∫ x, edgeMoment p x ∂samples B (Fin n)) ≤ momentCap B p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have b (e : Edge n) := link_moment B e (zero_lt_one.trans_le p1) p3
  have i (e : Edge n) (_ : e ∈ Finset.univ) := (b e).1
  refine ⟨(integrable_finsetSum _ i).div_const _,?_⟩
  unfold CoulombR3.Section4.Energy.edgeMoment
  rw [integral_div,integral_finsetSum _ i,div_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (fun e _ => (b e).2)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Edge,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma kin_cap (h : inside B x) : kin x ≤ (1/2:ℝ)*B.C0^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold kin mean
  rw [div_le_iff₀ np]
  apply (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (ke_bound (h.base i))).trans_eq
  simp [mul_comm]

lemma initial_major (p1 : 1 ≤ p) (h : inside B x) :
    initial x ^ p ≤ (1/2:ℝ)*((2+B.C0^2)^p + edgeMoment p x) := by
  have l : initial x ≤ (1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x) := by
    unfold initial CoulombR3.Section4.Energy.total
    linarith [kin_cap h]
  have b : ((1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x))^p ≤
      1/2*(2+B.C0^2)^p+1/2*(2*pot x)^p :=
    (convexOn_rpow p1).2 (show 2+B.C0^2 ∈ Ici (0:ℝ) by rw [mem_Ici]; positivity)
      (show 2*pot x ∈ Ici (0:ℝ) from mul_nonneg (by norm_num) (pot_nn x))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  apply (Real.rpow_le_rpow (zero_le_one.trans (initial_one x)) l
    (zero_le_one.trans p1)).trans
  apply b.trans
  linarith [jensen p1 x]
end

section
open ProbabilityTheory
variable [NeZero n]

def initialCap (B : IntervalBackground) (p : ℝ) :=
  (1/2:ℝ)*((2+B.C0^2)^p + momentCap B p)

theorem initial_moment (B : IntervalBackground) (p1 : 1 ≤ p) (p3 : p < 3) (n : ℕ) [NeZero n] :
    Integrable (fun x => initial x ^ p) (samples B (Fin n)) ∧
    (∫ x, initial x ^ p ∂samples B (Fin n)) ≤ initialCap B p := by
  obtain ⟨i,b⟩ := edge_mean B p1 p3 n
  let v := (2+B.C0^2)^p
  have j := ((integrable_const v).add i).const_mul (1/2:ℝ)
  have h := (inside_ae B n).mono fun _ h => initial_major p1 h
  have g : Integrable (fun x => initial x ^ p) (samples B (Fin n)) :=
    j.mono' ((initial_m n).pow_const p).aestronglyMeasurable
      (h.mono fun x hx => (Real.norm_of_nonneg (Real.rpow_nonneg
        (zero_le_one.trans (initial_one x)) p)).le.trans hx)
  refine ⟨g,(integral_mono_ae g j h).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add (integrable_const _) i,
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl b) (by norm_num)
end

lemma across (B : IntervalBackground) {f : ℝ → R3}
    (c : ContinuousOn f (Icc 0 B.T)) (ht : t ∈ Icc 0 B.T) :
    ‖∫ r in Icc 0 t, f r‖^2 ≤ ∫ r in Icc 0 B.T, ‖f r‖^2 := by
  have b := setIntegral_mono_set (μ:=volume) c.norm.integrableOn_Icc
    (Eventually.of_forall fun _ => norm_nonneg _)
    (s:=Icc 0 t) (Eventually.of_forall fun _ hu => Icc_subset_Icc_right ht.2 hu)
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans b) 2).trans
    (square_integral (interval_mass B) c.norm.integrableOn_Icc (c.norm.pow 2).integrableOn_Icc)

lemma travel (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : t ∈ Icc 0 B.T)
    (i : Fin n) (h : ‖x i‖ ≤ R) :
    ‖(run x t i).1‖^2 ≤ 2*R^2 + 4 * ∫ r in Icc 0 B.T, ke (run x r i) := by
  have e := (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add
    (run x t i).1 (x i).1) 2)
  rw [motion_eq np hx ht.1] at e
  have u := across B (motion_cont np hx B.T i) ht
  have v := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans h) 2
  unfold ke
  rw [integral_const_mul]
  nlinarith only [e,u,v,sq_nonneg (‖∫ r in Icc 0 t, (run x r i).2‖-‖(x i).1‖)]

lemma kinetic_integral (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (B : IntervalBackground) :
    (∑ i, ∫ r in Icc 0 B.T, ke (run x r i))/n ≤ initial x := by
  have c : ContinuousOn (fun r => kin (run x r)) (Icc 0 B.T) :=
    (kin_c n).comp_continuousOn ((run_spec np hx).2.1.mono Icc_subset_Ici_self)
  have e : (∫ r in Icc 0 B.T, kin (run x r)) =
      (∑ i, ∫ r in Icc 0 B.T, ke (run x r i))/n := by
    have j (i : Fin n) (_ : i ∈ Finset.univ) :
        IntegrableOn (fun r => ke (run x r i)) (Icc 0 B.T) :=
      (continuousOn_const.mul ((motion_cont np hx B.T i).norm.pow 2)).integrableOn_Icc
    unfold kin mean
    rw [integral_div,integral_finsetSum _ j]
  rw [←e]
  exact (integral_mono_ae c.integrableOn_Icc (integrable_const (initial x))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ h => kinetic_cap np hx h.1)).trans
      (int_const_le (interval_mass B) (zero_le_one.trans (initial_one x)))

theorem phase_cap (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : t ∈ Icc 0 B.T)
    (b : ∀ i, ‖x i‖ ≤ R) :
    phaseMoment (run x t) ≤ 2*R^2 + 6*initial x := by
  have w (i : Fin n) : sq (run x t i) 0 ≤ 2*R^2 +
      4*(∫ r in Icc 0 B.T, ke (run x r i)) + 2*ke (run x t i) := by
    have l := travel np hx ht i (b i)
    simp only [CoulombR3.Section4.Quadratic.sq,Prod.fst_zero,Prod.snd_zero,sub_zero,ke] at l ⊢
    linarith
  unfold phaseMoment mean
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => w i) np.le).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,add_div]
  rw [mul_div_cancel_left₀ _ np.ne',mul_div_assoc,mul_div_assoc]
  have k := kinetic_cap np hx ht.1
  unfold kin mean at k
  linarith [kinetic_integral np hx B]

def combinedError (B : IntervalBackground) (x : State n) (t : ℝ) :=
  observed B x t ^ 2 + errors B x t

def peak (B : IntervalBackground) (x : State n) := bulkSupOn (combinedError B x) B.T

def coeff (B : IntervalBackground) := 13 + 8 * B.C0^2 + (kinF B 0 + potF B 0)

lemma coeff_pos (B : IntervalBackground) : 0 < coeff B := by
  unfold coeff
  exact add_pos_of_pos_of_nonneg (by positivity) (add_nonneg (kinF_nn ..) (potF_nn ..))

lemma combined_nn (B : IntervalBackground) (x : State n) (t : ℝ) :
    0 ≤ combinedError B x t := add_nonneg (sq_nonneg _) (errors_nn ..)

lemma error_cap (G : FlowData a T) (np : 0 < (n:ℝ)) (hx : x ∈ safe 0)
    (ht : t ∈ Icc 0 T) :
    errors G.extended x t ≤ initial x + (kinF G.extended 0 + potF G.extended 0) := by
  have a := abs_sub (kin (run x t)) (kinF G.extended t)
  have b := abs_sub (pot (run x t)) (potF G.extended t)
  rw [abs_of_nonneg (kin_nn _),abs_of_nonneg (kinF_nn ..)] at a
  rw [abs_of_nonneg (pot_nn _),abs_of_nonneg (potF_nn ..)] at b
  have e := conserved np hx ht.1
  unfold initial CoulombR3.Section4.Energy.total errors at *
  linarith [conservation G ht]

theorem combined_cap [NeZero n] (G : FlowData a T) (np : 0 < (n:ℝ))
    (hx : x ∈ safe 0) (u : inside G.extended x) (ht : t ∈ Icc 0 T) :
    combinedError G.extended x t ≤ coeff G.extended * initial x := by
  let B := G.extended
  have := B.hf_prob t ht
  have w : observed B x t ^ 2 ≤ 2*phaseMoment (run x t)+4*B.C0^2 := by
    rw [observed,empirical_eq (inj_safe (safe_run np hx ht.1))]
    exact phase_assign _ (supports ht)
  have l := mul_le_mul_of_nonneg_left (initial_one x)
    (add_nonneg (show 0 ≤ 8*B.C0^2 by positivity) (add_nonneg (kinF_nn B 0) (potF_nn B 0)))
  unfold combinedError coeff
  linarith [phase_cap (B:=G.extended) np hx ht u.base,error_cap G np hx ht]

section
open ProbabilityTheory
variable [NeZero n]

def region (B : IntervalBackground) (n : ℕ) := {x : State n | x ∈ safe 0 ∧ inside B x}

lemma region_meas (B : IntervalBackground) (n : ℕ) : MeasurableSet (region B n) := by
  change MeasurableSet (Particles.safe 0 ∩ {x : State n | inside B x})
  refine (open_safe (n:=n) 0).measurableSet.inter ?_
  unfold inside
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun ((B.hf_meas 0).comp (measurable_pi_apply i))
      (measurable_const (a:=(0:ℝ)))).compl

lemma in_region (B : IntervalBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), x ∈ region B n := (safe_ae B n).and (inside_ae B n)

lemma combined_cont (B : IntervalBackground) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 B.T) :
    Continuous fun x : region B n => combinedError B x.val t := by
  have m := B.hf_prob t ht
  have f := fixed_on (s:=region B n) np (fun _ h => h.1) ht.1
  have p : Continuous (fun x : region B n => pot (run x.val t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (pot_c (safe_run np x.property.1 ht.1)).comp_of_eq f.continuousAt rfl
  have v : Continuous (fun x : region B n => observed B x.val t ^ 2) := by
    exact ((assign_cont (n:=n) (supports ht)).comp f).congr fun x =>
      (empirical_eq (inj_safe (safe_run np x.property.1 ht.1)) _).symm
  exact v.add ((((kin_c n).comp f).sub continuous_const).abs.add (p.sub continuous_const).abs)

lemma combined_bdd (G : FlowData a T) (np : 0 < (n:ℝ))
    (h : x ∈ region G.extended n) : BddAbove (combinedError G.extended x '' Icc 0 T) := by
  refine ⟨coeff G.extended * initial x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact combined_cap G np h.1 h.2 ht

theorem peak_meas (G : FlowData a T) (n : ℕ) [NeZero n] :
    AEMeasurable (peak G.extended) (samples G.extended (Fin n)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [←Measure.restrict_eq_self_of_ae_mem (in_region G.extended n)]
  apply aemeasurable_restrict_of_measurable_subtype (region_meas _ _)
  exact sup_meas (F:=fun x : region G.extended n => combinedError G.extended x.val)
    (T:=G.extended.T) (fun t ht => combined_cont _ np ht)
    (fun x => combined_bdd G np x.property)

theorem peak_cap (G : FlowData a T) (n : ℕ) [NeZero n] :
    ∀ᵐ x ∂samples G.extended (Fin n),
      0 ≤ peak G.extended x ∧ peak G.extended x ≤ coeff G.extended * initial x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  filter_upwards [in_region G.extended n] with x hx
  exact ⟨(combined_nn G.extended x 0).trans
    (le_csSup (combined_bdd G np hx) ⟨0,G.origin,rfl⟩),
    CoulombR3.Section4.Energy.sup_le G.origin.2 (fun _ ht => combined_cap G np hx.1 hx.2 ht)⟩
end

section
variable {u : ∀ n : ℕ, State n → Prop} {g : ∀ n : ℕ, State n → ℝ} {r₀ : ℕ → ℝ}

lemma fail_limit (h : High B u) :
    Tendsto (fun n => (samples B (Fin n)).real (High.domain B u n)ᶜ) atTop (𝓝 0) := by
  have l := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.full.limit
  rw [ENNReal.toReal_zero] at l
  exact l

def Vanishes (B : IntervalBackground) (g : ∀ n : ℕ, State n → ℝ) (p : ℝ) :=
  (∀ᶠ n : ℕ in atTop, MemLp (g n) (ENNReal.ofReal p) (samples B (Fin n))) ∧
  Tendsto (fun n => ∫ x, ‖g n x‖ ^ p ∂samples B (Fin n)) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) (samples B (Fin n))) atTop (𝓝 0)

theorem from_moment (hp : 0 < p) (pb : p < b)
    (h : High B u) (small : Tendsto r₀ atTop (𝓝 0)) (nn : ∀ n, 0 ≤ r₀ n)
    (data : ∀ᶠ n : ℕ in atTop,
      AEMeasurable (g n) (samples B (Fin n)) ∧
      Integrable (fun x => ‖g n x‖^b) (samples B (Fin n)) ∧
      (∫ x, ‖g n x‖^b ∂samples B (Fin n)) ≤ C ∧
      ∀ᵐ x ∂samples B (Fin n), u n x → ‖g n x‖ ≤ r₀ n) : Vanishes B g p := by
  have i : ∀ᶠ n : ℕ in atTop, Integrable (fun x => ‖g n x‖^p) (samples B (Fin n)) :=
    data.mono fun _ a => integrable_norm_rpow_of_le a.1.aestronglyMeasurable
      hp.le (hp.trans pb).le pb.le a.2.1
  have m : Tendsto (fun n => ∫ x, ‖g n x‖ ^ p ∂samples B (Fin n)) atTop (𝓝 0) := by
    have w := zero_power (fail_limit h)
      (show 0 < 1-p/b by rw [sub_pos];exact (div_lt_one (hp.trans pb)).mpr pb)
    have v := (zero_power small hp).add (w.const_mul (C^(p/b)))
    rw [mul_zero,add_zero] at v
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg _) _) ?_ v
    filter_upwards [data] with n a
    apply split_event a.1 hp pb a.2.1 a.2.2.1 High.dom_meas (nn n)
    exact a.2.2.2.mono fun x e b => e (High.valid b)
  refine ⟨(data.and i).mono (fun n h => (lp_real h.1.1 hp).mpr h.2),m,?_⟩
  have e := ENNReal.tendsto_ofReal (zero_power m (show 0 < 1/p by positivity))
  rw [ENNReal.ofReal_zero] at e
  exact e.congr' ((data.and i).mono fun n h => (lp_integral h.1.1 hp h.2).symm)
end

lemma dominated_initial (B : IntervalBackground) {f : State n → ℝ} [NeZero n]
    (m : AEMeasurable f (samples B (Fin n))) (cp : 0 ≤ C) (p1 : 1 ≤ p) (p3 : p < 3)
    (b : ∀ᵐ x ∂samples B (Fin n), ‖f x‖ ≤ C*initial x) :
    Integrable (fun x => ‖f x‖ ^ p) (samples B (Fin n)) ∧
    (∫ x, ‖f x‖ ^ p ∂samples B (Fin n)) ≤ C^p * initialCap B p := by
  have h := initial_moment B p1 p3 n
  have d : ∀ᵐ x ∂samples B (Fin n), ‖f x‖ ^ p ≤ C^p * initial x ^ p := by
    filter_upwards [b] with x hx
    rw [←Real.mul_rpow cp (zero_le_one.trans (initial_one x))]
    exact Real.rpow_le_rpow (norm_nonneg _) hx (zero_le_one.trans p1)
  have j := h.1.const_mul (C^p)
  have i : Integrable (fun x => ‖f x‖^p) (samples B (Fin n)) :=
    j.mono' (m.norm.pow_const p).aestronglyMeasurable (d.mono fun x hx =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).le.trans hx)
  refine ⟨i,(integral_mono_ae i j d).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

def Limits (B : IntervalBackground) (ε : ℝ) (x : State n) :=
  rates B x ∧ ∀ t ∈ Icc 0 B.T, errors B x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

def threshold (B : IntervalBackground) (ε : ℝ) (n : ℕ) :=
  (upperConst B * (n:ℝ)^(-(1/6:ℝ)))^2 + (n:ℝ)^(-(1/2:ℝ)+ε)

lemma threshold_small (B : IntervalBackground) (small : ε < 1/12) :
    Tendsto (threshold B ε) atTop (𝓝 0) := by
  have h := ((decay_power (show -(1/6:ℝ) < 0 by norm_num)).const_mul (upperConst B)).pow 2
  have k := h.add (decay_power (show -(1/2:ℝ)+ε < 0 by linarith))
  rw [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at k
  exact k

lemma peak_small (h : Limits B ε x) : peak B x ≤ threshold B ε n := by
  apply CoulombR3.Section4.Energy.sup_le B.hT.le
  intro t ht
  exact add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.1 t ht).2 2) (h.2 t ht)

theorem peak_vanishes (G : FlowData a T) (small : ε < 1/12)
    (h : High G.extended (fun _ => Limits G.extended ε)) (p1 : 1 ≤ p) (p3 : p < 3) :
    Vanishes G.extended (fun _ => peak G.extended) p := by
  obtain ⟨b,pb,b3⟩ := exists_between p3
  let B := G.extended
  apply from_moment (C:=coeff B ^ b * initialCap B b) (zero_lt_one.trans_le p1) pb h
    (threshold_small B small) (fun n => by unfold threshold;positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  let : NeZero n := ⟨np.ne'⟩
  have g := peak_cap G n
  have i := dominated_initial B (peak_meas G n) (coeff_pos B).le (p1.trans pb.le) b3
    (g.mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2)
  exact ⟨peak_meas G n,i.1,i.2,g.mono fun x e l => (Real.norm_of_nonneg e.1).le.trans
    (peak_small l)⟩

section
variable {u : ∀ n : ℕ, State n → Prop}

lemma all_sizes (h : High B u) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ, 0 < n →
      1-C*(n:ℝ)^(-d) ≤ (samples B (Fin n)).real (High.domain B u n) := by
  obtain ⟨C,d,cp,dp,l⟩ := h.full
  obtain ⟨L,lp,a⟩ := finite_prefix l dp
  refine ⟨C+L,d,add_pos_of_nonneg_of_pos cp lp,dp,?_⟩
  intro n np
  have w : (samples B (Fin n)).real (High.domain B u n)ᶜ ≤ (C+L)*(n:ℝ)^(-d) := by
    rcases a n np with b|b
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right lp.le)
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-d)))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal (by positivity))
    exact measureReal_le_one.trans (b.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left cp) (by positivity)))
  rw [probReal_compl_eq_one_sub High.dom_meas] at w
  linarith

def Success (B : IntervalBackground) (u : ∀ n : ℕ, State n → Prop) (C d : ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
    1-C*(n:ℝ)^(-d) ≤ (samples B (Fin n)).real E ∧ ∀ x ∈ E, u n x

lemma success (h : High B u) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ Success B u C d := by
  obtain ⟨C,d,cp,dp,l⟩ := all_sizes h
  exact ⟨C,d,cp,dp,fun n np =>
    ⟨High.domain B u n,High.dom_meas,l n np,fun _ v => High.valid v⟩⟩
end

lemma limits_high (G : FlowData a T) (ep : 0 < ε) (small : ε < 1/12)
    (cp : 0 < C) (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    High G.extended (fun _ => Limits G.extended ε) :=
  (high_rate G small h).both (energy_rate G h cp ep)

def Bounds (B : IntervalBackground) (ε c C : ℝ) (x : State n) :=
  ∀ t ∈ Icc 0 B.T,
    c*(n:ℝ)^(-(1/6:ℝ)) ≤ observed B x t ∧
    observed B x t ≤ C * (n:ℝ)^(-(1/6:ℝ)) ∧
    errors B x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

lemma Limits.weaken (h : Limits B ε x) (lc : c ≤ spacing B/2) (uc : upperConst B ≤ C) :
    Bounds B ε c C x := by
  intro t ht
  have w : 0 ≤ (n:ℝ)^(-(1/6:ℝ)) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right lc w).trans (h.1 t ht).1,
    (h.1 t ht).2.trans (mul_le_mul_of_nonneg_right uc w),h.2 t ht⟩

end CoulombR12.Energy
end
