import CoulombR12.Convergence.Probability

/-! Two-sided quadratic Wasserstein bounds on a common event. The particle,
transport plan and cost definitions are the original ATG definitions. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace CoulombR12.Quadratic
open CoulombR3.Section4.Quadratic hiding empirical_flow_eq supports massConst const_nn ball_cost margin spacing spacing_pos enough lower factor factor_pos flow_lip flow_ae lift_assign labelDist labelSup label_le label_sq phase_sq label_mean lifted upperConst upperConst_pos observed rates empirical_rate high_rate
open CoulombR3.Section4.Averages hiding safe_ae global initialD D_ae partition chebyshev prefactor D_high

variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}

theorem empirical_flow_eq [NeZero n] (hx : Injective x) (ht : t ∈ Icc 0 B.T) :
    w2 (empirical x) (phaseDensity (B.f t)) ^ 2 =
      infCost (fun i z => sq (x i) (B.Φ t z)) (uniform n) (phaseDensity (B.f 0)) := by
  let e := (measurable_of_finite x).measurableEmbedding hx
  have h : LeftInverse (B.Ψ t 0) (B.Φ t) := by
    intro z
    rw [←B.hΨ_zero _ ht, B.hΨ_comp _ ⟨(neg_nonpos.mpr B.hTbar.le).trans ht.1,ht.2⟩ _
      ⟨neg_nonpos.mpr B.hTbar.le,B.hT.le⟩,B.hΨ_self]
  rw [w2_sq,← B.hΦ_transport t ht]
  exact congrArg sInf (costs_map _ _ (measurable_of_finite x) (B.hΦ_meas t)
    e.measurable_invFun (B.hΨ_meas t 0) e.leftInverse_invFun h sq_meas)

section
lemma supports (ht : t ∈ Icc 0 B.T) : confined (phaseDensity (B.f t)) B.C0 := by
  filter_upwards [phaseDensity_support_ae B.toVlasovBackground ht] with z hz
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

variable {q : Measure (Fin n × PhasePoint)} [NeZero n]
end

def massConst (B : IntervalBackground) :=
  B.Cf * volume.real (Metric.ball (0:PhasePoint) 1)

lemma const_nn (B : IntervalBackground) : 0 ≤ massConst B :=
  mul_nonneg B.hCf.le measureReal_nonneg

lemma ball_cost (ht : t ∈ Icc 0 B.T) (hr : 0 ≤ r) (z : PhasePoint) :
    (phaseDensity (B.f t)).real (Metric.closedBall z r) ≤ massConst B * r^6 := by
  have haar : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let A := Metric.closedBall z r
  have h : MeasurableSet A := measurableSet_closedBall
  have fin : Integrable (A.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (isCompact_closedBall z r).measure_lt_top.ne).integrable_indicator h
  have q := integral_phaseDensity_le B.toVlasovBackground ht
    (fun x => indicator_nonneg (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) x) fin
  rw [integral_indicator_const _ h,integral_indicator_const _ h,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at q
  apply q.trans_eq
  have dim : Module.finrank ℝ PhasePoint = 6 := by
    simp [PhasePoint,R3,Module.finrank_prod]
  unfold A massConst
  rw [Measure.addHaar_real_closedBall _ _ hr,dim]
  ring

lemma margin (ht : t ∈ Icc 0 B.T) (x : State n)
    (hr : 0 ≤ r) (l : n * (massConst B * r^6) ≤ (1:ℝ)/2) :
    1/2 ≤ (phaseDensity (B.f t)).real (unionBall x r)ᶜ := by
  have := B.hf_prob _ ht
  rw [probReal_compl_eq_one_sub (show MeasurableSet (unionBall x r) from
    MeasurableSet.iUnion fun _ => measurableSet_closedBall)]
  have b := (measureReal_iUnion_fintype_le (μ:=phaseDensity (B.f t))
    (fun i => Metric.closedBall (x i) r)).trans
      (Finset.sum_le_sum fun i _ => ball_cost ht hr (x i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  unfold unionBall
  linarith

def spacing (B : IntervalBackground) := (1+2*massConst B)⁻¹

lemma spacing_pos (B : IntervalBackground) : 0 < spacing B := by
  have := const_nn B
  unfold spacing; positivity

lemma enough (B : IntervalBackground) (np : 0 < (n:ℝ)) :
    (n:ℝ) * (massConst B * (spacing B * (n:ℝ)^(-(1/6:ℝ)))^6) ≤ 1/2 := by
  have hp := spacing_pos B
  have a := const_nn B
  have l : spacing B ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have q : spacing B ^ 6 ≤ spacing B := pow_le_of_le_one hp.le l (by decide)
  have b : massConst B * spacing B ≤ 1/2 := by
    rw [spacing,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  rw [mul_pow,← Real.rpow_mul_natCast np.le,show -(1/6:ℝ)*(↑(6:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left q a).trans b)
  field_simp

/-- (emprate), deterministic lower bound. This holds for arbitrary positions,
including coincident atoms and configurations outside the good event. -/
theorem lower [NeZero n] (x : State n) (ht : t ∈ Icc 0 B.T) :
    (spacing B/2) * (n:ℝ)^(-(1/6:ℝ)) ≤ w2 (empirical x) (phaseDensity (B.f t)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have cp := spacing_pos B
  have := B.hf_prob t ht
  have hs := min_cost x _ (supports ht) (by positivity)
    (margin ht x (by positivity) (enough B np))
  have nn : 0 ≤ w2 (empirical x) (phaseDensity (B.f t)) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (spacing B * (n:ℝ)^(-(1/6:ℝ)))]

end CoulombR12.Quadratic

namespace CoulombR12.Averages
open CoulombR3.Section4.Quadratic hiding empirical_flow_eq supports massConst const_nn ball_cost margin spacing spacing_pos enough lower factor factor_pos flow_lip flow_ae lift_assign labelDist labelSup label_le label_sq phase_sq label_mean lifted upperConst upperConst_pos observed rates empirical_rate high_rate
open CoulombR12.Quadratic
open CoulombR3.Section4.Averages hiding safe_ae global initialD D_ae partition chebyshev prefactor D_high
open CoulombR3.Section4.Matching
open ProbabilityTheory

variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}

lemma safe_ae (B : IntervalBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), x ∈ safe 0 := by
  change ∀ᵐ x ∂samples B (Fin n), ∀ i j, i ≠ j → 0 < ‖diff x i j‖
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases ne : i = j
  · exact Eventually.of_forall fun _ h => (h ne).elim
  have u : ∀ᵐ x ∂samples B (Fin n), 0 < ‖diff x i j‖ := by
    let E := {x : State n | ¬0 < ‖diff x i j‖}
    rw [ae_iff]
    change samples B (Fin n) E = 0
    rw [←measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    let M := pairPositionBound B.toVlasovBackground
    have v : Tendsto (fun r : ℝ => M*r^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => M * r^3) by fun_prop).continuousWithinAt
        (x:=(0:ℝ)) (s:=Ioi (0:ℝ)) |>.tendsto
    apply ge_of_tendsto v
    filter_upwards [self_mem_nhdsWithin] with r hr
    have b := initial_position_pair_le _ (trial B n) ne (le_of_lt hr)
    apply le_trans _ b
    exact measureReal_mono fun x hx => (not_lt.mp hx).trans_lt hr
  exact u.mono fun _ e _ => e

lemma global (B : IntervalBackground) (np : 0 < (n:ℝ)) :
    ∀ᵐ x ∂samples B (Fin n), run x 0 = x ∧ ContinuousOn (run x) (Ici 0) ∧
      ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (run x) (rhs (run x t)) (Ici 0) t ∧
        energy (run x t) = energy x ∧ run x t ∈ safe (radius x) ∧ run x t ∈ safe 0 := by
  filter_upwards [safe_ae B n] with x hx
  obtain ⟨a,b,_,c⟩ := run_spec np hx
  exact ⟨a,b,fun t e => ⟨(c t e).1,(c t e).2.1,(c t e).2.2,safe_run np hx e⟩⟩

section
variable [IsProbabilityMeasure ρ] [NeZero n] {E : Set PhasePoint}

def initialD (B : IntervalBackground) (x : State n) :=
  w2 (empirical x) (phaseDensity (B.f 0))^2

lemma D_ae (B : IntervalBackground) (n : ℕ) [NeZero n] :
    initialD B =ᵐ[samples B (Fin n)] fun x => assign x (phaseDensity (B.f 0)) := by
  filter_upwards [safe_ae B n] with x hx
  exact empirical_eq (inj_safe hx) _

/-- Both estimates in (partition), for the actual squared Euclidean W₂. -/
theorem partition (B : IntervalBackground) (n : ℕ) [NeZero n] :
    MemLp (initialD B) 2 (samples B (Fin n)) ∧
    (∫ x, initialD B x ∂samples B (Fin n)) ≤ 1632*B.C0^2*(n:ℝ)^(-(1/3:ℝ)) ∧
    variance (initialD B) (samples B (Fin n)) ≤ 64*B.C0^4/n := by
  have m : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  have v := supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩
  have p := zero_lt_one.trans_le B.hC0
  rw [integral_congr_ae (D_ae B n),variance_congr (D_ae B n)]
  exact ⟨(assign_l2 v).ae_eq (D_ae B n).symm,expectation v p,dispersion v p⟩
end

lemma chebyshev {F : ∀ n : ℕ, State n → ℝ}
    (cp : 0 ≤ C) (hp : 0 < 1+2*a)
    (h : ∀ᶠ n : ℕ in atTop, MemLp (F n) 2 (samples B (Fin n)) ∧
      variance (F n) (samples B (Fin n)) ≤ C/n) :
    High B (fun n y => |F n y - ∫ x, F n x ∂samples B (Fin n)| ≤ (n:ℝ)^a) := by
  refine (Decay.power cp hp).mono ?_
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n b en
  have np : 0 < (n:ℝ) := by exact_mod_cast en
  have e := meas_ge_le_variance_div_sq b.1 (show 0 < (n:ℝ)^a by positivity)
  apply le_trans _ (e.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
    b.2 (sq_nonneg _)).trans_eq (quotient_square np C a))))
  exact measure_mono fun _ hx => (lt_of_not_ge hx).le

def prefactor (B : IntervalBackground) := 1632*B.C0^2 + 1

lemma D_high (B : IntervalBackground) :
    High B (fun n y => initialD B y ≤ prefactor B * (n:ℝ)^(-(1/3:ℝ))) := by
  have b := chebyshev (B:=B) (F:=fun _ => initialD B) (by positivity : 0 ≤ 64*B.C0^4)
    (by norm_num : (0:ℝ) < 1+2*(-(1/3:ℝ))) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n en
      let : NeZero n := ⟨en.ne'⟩
      exact ⟨(partition B n).1,(partition B n).2.2⟩)
  apply b.mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en y h
  let : NeZero n := ⟨en.ne'⟩
  unfold prefactor
  linarith [(partition B n).2.1,(abs_le.mp h).2]

end CoulombR12.Averages

namespace CoulombR12.Quadratic
open CoulombR3.Section4.Quadratic hiding empirical_flow_eq supports massConst const_nn ball_cost margin spacing spacing_pos enough lower factor factor_pos flow_lip flow_ae lift_assign labelDist labelSup label_le label_sq phase_sq label_mean lifted upperConst upperConst_pos observed rates empirical_rate high_rate
open CoulombR3.Section4.Averages hiding safe_ae global initialD D_ae partition chebyshev prefactor D_high

variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}

def factor (B : IntervalBackground) := Real.exp (max 1 B.L0 * (B.T-0))

lemma factor_pos (B : IntervalBackground) : 0 < factor B := Real.exp_pos _

lemma flow_lip (S : FlowData a T) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖S.extended.Φ t z - S.extended.Φ t w‖ ≤ factor S.extended * ‖z-w‖ := by
  have g := S.field.flow_uniform_lip S.origin ht
    (integrableOn_zero (μ:=volume) (s:=Icc (0:ℝ) T))
  change ‖S.Φ t z - S.Φ t w‖ ≤ _
  rw [S.eval ht,S.eval ht]
  have b := g.dist_le_mul z w
  rw [dist_eq_norm,dist_eq_norm] at b
  exact b

lemma flow_ae (ht : t ∈ Icc 0 B.T) :
    ∀ᵐ z ∂phaseDensity (B.f 0), ‖B.Φ t z‖ ≤ B.C0 :=
  ae_of_ae_map (B.hΦ_meas t).aemeasurable (by rw [B.hΦ_transport _ ht]; exact supports ht)

lemma lift_assign [NeZero n] (ht : t ∈ Icc 0 B.T) (kp : 0 < K)
    (v : ∀ z w, ‖B.Φ t z-B.Φ t w‖ ≤ K * ‖z-w‖) (x y : State n) :
    w2 (empirical x) (phaseDensity (B.f t))^2 ≤
      (∑ i, 2 * sq (x i) (B.Φ t (y i))) / n + 4*K^2*assign y (phaseDensity (B.f 0)) := by
  have m : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  let d (i : Fin n) := 2 * sq (x i) (B.Φ t (y i))
  rw [add_comm,← sub_le_iff_le_add,mul_comm (4*K^2),←div_le_iff₀ (by positivity)]
  apply le_csInf (assign_has y (supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩))
  rintro _ ⟨π,h,_,rfl⟩
  have e := plan_finite h (measurable_of_finite x) (B.hΦ_meas t)
    (Eventually.of_forall (norm_le_pi_norm x)) (flow_ae ht)
  have a := move_cost h (measurable_of_finite x) (B.hΦ_meas t) sq_meas sq_nn e
  rw [B.hΦ_transport t ht] at a
  have il : Integrable (fun p => d p.1) π := by
    have m : MeasurePreserving Prod.fst π (uniform n) := ⟨measurable_fst,h.left⟩
    exact (m.integrable_comp (measurable_of_finite d).aestronglyMeasurable).mpr Integrable.of_finite
  have ir := (assign_finite y h (supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩)).const_mul (4*K^2)
  have b := integral_mono e (il.add ir) (fun p => flow_cost v (x p.1) (y p.1) p.2)
  simp only [Pi.add_apply] at b
  rw [integral_add il ir,h.intLeft (measurable_of_finite d),uniform_integral,integral_const_mul] at b
  rw [div_le_iff₀ (by positivity), sub_le_iff_le_add',mul_comm _ (4*K^2),w2_sq]
  exact a.trans b

def labelDist (B : IntervalBackground) (x : State n) (i : Fin n) (t : ℝ) :=
  ‖(run x t i).1 - (B.Φ t (x i)).1‖ + ‖(run x t i).2 - (B.Φ t (x i)).2‖

def labelSup (B : IntervalBackground) (x : State n) (i : Fin n) :=
  bulkSupOn (fun t => labelDist B x i t ^ 2) B.T

lemma label_le (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ≤ Rates.error B x i :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.sup i t ht)

lemma label_sq (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ^ 2 ≤ Rates.error B x i ^ 2 :=
  pow_le_pow_left₀ (by unfold labelDist;positivity) (label_le h i ht) _

lemma phase_sq (h : Rates.Good B C c ε x) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    sq (run x t i) (B.Φ t (x i)) ≤ Rates.error B x i ^ 2 := by
  refine le_trans ?_ (label_sq h i ht)
  unfold CoulombR3.Section4.Quadratic.sq labelDist
  rw [add_sq,add_right_comm]
  exact le_add_of_nonneg_right (by positivity)

lemma label_mean (h : Rates.Good B C c ε x) :
    (∑ i, labelSup B x i) / n ≤ (n:ℝ)^(-1+ε) := by
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
    (by positivity)) h.strong
  apply csSup_le ((nonempty_Icc.mpr B.hT.le).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact label_sq h i ht

lemma lifted (S : FlowData a T)
    (h : Rates.Good S.extended C c ε x)
    (ht : t ∈ Icc 0 T) [NeZero n] :
    w2 (empirical (run x t)) (phaseDensity (S.extended.f t))^2 ≤
      2*(n:ℝ)^(-1+ε)+4*factor S.extended^2*Averages.initialD S.extended x := by
  apply (lift_assign (B:=S.extended) ht (factor_pos _) (flow_lip S ht) (run x t) x).trans
  unfold Averages.initialD
  rw [empirical_eq (inj_safe h.init)]
  apply add_le_add_left
  rw [←Finset.mul_sum,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => phase_sq h i ht) (by positivity)) h.strong

def upperConst (B : IntervalBackground) :=
  Real.sqrt (2 + 4*factor B^2*Averages.prefactor B)

lemma upperConst_pos (B : IntervalBackground) : 0 < upperConst B := by
  unfold upperConst Averages.prefactor
  positivity

def observed (B : IntervalBackground) (x : State n) (t : ℝ) :=
  w2 (empirical (run x t)) (phaseDensity (B.f t))

def rates (B : IntervalBackground) (x : State n) :=
  ∀ t ∈ Icc 0 B.T, (spacing B/2)*(n:ℝ)^(-(1/6:ℝ)) ≤ observed B x t ∧
      observed B x t ≤ upperConst B * (n:ℝ)^(-(1/6:ℝ))

/-- (emprate) holds at all times on a single event. -/
theorem empirical_rate [NeZero n] (S : FlowData a T) (small : ε < 1/12)
    (h : Rates.Good S.extended C c ε x)
    (init : Averages.initialD S.extended x ≤ Averages.prefactor S.extended *
      (n:ℝ)^(-(1/3:ℝ))) : rates S.extended x := by
  intro t ht
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have l := Real.rpow_le_rpow_of_exponent_le u (show -1+ε ≤ -(1/3:ℝ) by linarith)
  refine ⟨lower (run x t) ht, le_of_sq_le_sq ?_ (mul_nonneg (upperConst_pos _).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  unfold upperConst
  rw [mul_pow,Real.sq_sqrt (by unfold Averages.prefactor;positivity),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n),show -(1/6:ℝ)*(↑(2:ℕ):ℝ) = -(1/3:ℝ) by norm_num]
  apply (lifted S h ht).trans
  rw [add_mul,mul_assoc (4*_)]
  exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left init (by positivity))

theorem high_rate (S : FlowData a T) (small : ε < 1/12)
    (h : High S.extended (fun _ => Rates.Good S.extended C c ε)) :
    High S.extended (fun _ => rates S.extended) := by
  apply (h.both (Averages.D_high _)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np x hx
  let : NeZero n := ⟨np.ne'⟩
  exact empirical_rate S small hx.1 hx.2

end CoulombR12.Quadratic
end
