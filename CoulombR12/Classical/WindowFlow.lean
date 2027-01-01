import CoulombR12.Classical.Continuation
import CoulombR3.Section4.InitialWindowKernel
import CoulombR3.Section4.InitialWindowDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Window
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard Metric InitialWindow
open CoulombR12.C11 (Datum)

open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Datum} {P : Density T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


lemma gradient_integrable (P : Density T) (ht : 0 ≤ T) :
    IntegrableOn P.D₀ (Icc 0 T) :=
  (sup_integrable ht P.cj P.bj).congr_fun
    (fun t h => (P.d_eq t h).symm) measurableSet_Icc

lemma weighted (P : Density T) (ht : 0 ≤ T) (a : ℝ) :
    IntegrableOn (fun t => (t+a)*P.D₀ t) (Icc 0 T) :=
  (gradient_integrable P ht).continuousOn_mul (continuousOn_id.add continuousOn_const)
    isCompact_Icc

lemma gradient_nn (P : Density T) (ht : t ∈ Icc 0 T) : 0 ≤ P.D₀ t :=
  (norm_nonneg _).trans (P.bd t ht 0)

/-- Restriction in time can only decrease the field budget. -/
lemma shorten_budget (P : Density T)
    (hs : 0 ≤ S) (st : S ≤ T) (ha : 0 ≤ a) (ab : a ≤ b) :
    (∫ t in Icc 0 S, (t+a)*(P.shorten st).D₀ t) ≤ ∫ t in Icc 0 T, (t+b)*P.D₀ t := by
  have j := weighted P (hs.trans st) b
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right st
  apply (setIntegral_mono_on (weighted (P.shorten st) hs a)
    (j.mono_set i) measurableSet_Icc ?_).trans
  · refine setIntegral_mono_set j ?_ i.eventuallySubset
    exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t h =>
      mul_nonneg (add_nonneg h.1 (ha.trans ab)) (gradient_nn P h))
  · exact fun t h => mul_le_mul_of_nonneg_right (add_le_add_right ab _) (gradient_nn P (i h))

theorem eventually_budget (P : Density T) (ht : 0 < T)
    (admissible : (∫ t in Icc 0 T, t*P.D₀ t) < 1/16) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T ∧ (∫ t in Icc 0 T, (t+a)*P.D₀ t) ≤ 1/16 := by
  have g := gradient_integrable P ht.le
  have h : IntegrableOn (fun t => t*P.D₀ t) (Icc 0 T) :=
    g.continuousOn_mul continuousOn_id isCompact_Icc
  have c : Continuous (fun a : ℝ => (∫ t in Icc 0 T, t*P.D₀ t) +
      a*(∫ t in Icc 0 T, P.D₀ t)) := by fun_prop
  have e := c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
  have r : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (∫ t in Icc 0 T, t*P.D₀ t) +
      a*(∫ t in Icc 0 T, P.D₀ t) < 1/16 := e.eventually (gt_mem_nhds (by simpa using admissible))
  have ra : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have rb : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ≤ T := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht)
  obtain ⟨a,ha,at₀,f⟩ := (ra.and (rb.and r)).exists
  refine ⟨a,ha,at₀,?_⟩
  simp_rw [add_mul]
  rw [integral_add h (g.const_mul _),integral_const_mul]
  exact le_of_lt f
def height (I : Datum) := ⨆ z, I.p z
def grad (I : Datum) := ⨆ z, dn (fderiv ℝ I.p z)
def speed (I : Datum) := sSup ((fun z : PhasePoint => ‖z.2‖) '' tsupport I.p)

lemma occupied (I : Datum) : ∃ z, I.p z ≠ 0 := by
  by_contra! h
  have := I.prob
  have e : phaseDensity I.p univ = 1 := measure_univ
  simp [phaseDensity,h] at e

lemma in_support (h : I.p z ≠ 0) : z ∈ tsupport I.p :=
  subset_closure (show z ∈ Function.support I.p from h)

lemma outside (I : Datum) : ∃ z, I.p z = 0 := by
  by_contra! h
  have t : IsCompact (tsupport I.p) := I.compact
  rw [eq_univ_of_forall (fun z => in_support (h z))] at t
  exact noncompact_univ _ t

lemma height_bound (I : Datum) (z : PhasePoint) : I.p z ≤ height I := by
  obtain ⟨C,h⟩ := compact_bound I.compact I.c1.continuous
  exact le_ciSup (show BddAbove (range I.p) from
    ⟨C,by rintro _ ⟨y,rfl⟩; exact (le_abs_self _).trans (h y)⟩) z

lemma height_pos (I : Datum) : 0 < height I := by
  obtain ⟨z,h⟩ := occupied I
  exact (lt_of_le_of_ne (I.nn _) h.symm).trans_le (height_bound I z)

lemma grad_bound (I : Datum) (z : PhasePoint) : dn (fderiv ℝ I.p z) ≤ grad I := by
  obtain ⟨C,h⟩ := compact_bound (I.compact.fderiv ℝ) (I.c1.continuous_fderiv (by simp))
  exact le_ciSup (show BddAbove (range fun z => dn (fderiv ℝ I.p z)) from
    ⟨C,by rintro _ ⟨y,rfl⟩; exact (dn_le _).trans (h y)⟩) z

lemma initial_slope (I : Datum) : Slope I.p (grad I) :=
  slope_of_grad (fun z => (I.c1.differentiable (by simp) z).hasFDerivAt) (grad_bound I)

lemma grad_pos (I : Datum) : 0 < grad I := by
  obtain ⟨z,hz⟩ := occupied I
  obtain ⟨w,hw⟩ := outside I
  have h := initial_slope I z w
  rw [hw,sub_zero] at h
  exact pos_of_mul_pos_left ((norm_pos_iff.mpr hz).trans_le h) (norm_nonneg _)

lemma speed_max (I : Datum) :
    ∃ z ∈ tsupport I.p, ‖z.2‖ = speed I ∧ ∀ w ∈ tsupport I.p, ‖w.2‖ ≤ speed I := by
  obtain ⟨u,hu⟩ := occupied I
  have t : IsCompact (tsupport I.p) := I.compact
  obtain ⟨z,hz,m⟩ := t.exists_isMaxOn ⟨u,in_support hu⟩ continuous_snd.norm.continuousOn
  have ma : IsGreatest ((fun z : PhasePoint => ‖z.2‖) '' tsupport I.p) ‖z.2‖ :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact m hw⟩
  exact ⟨z,hz,ma.csSup_eq.symm,fun w h => (ma.2 ⟨w,h,rfl⟩).trans_eq ma.csSup_eq.symm⟩

lemma speed_bound (h : I.p z ≠ 0) : ‖z.2‖ ≤ speed I := by
  obtain ⟨_,_,_,a⟩ := speed_max I
  exact a _ (in_support h)

lemma speed_nn (I : Datum) : 0 ≤ speed I := by
  obtain ⟨z,hz⟩ := occupied I
  exact (norm_nonneg _).trans (speed_bound hz)

/-- Constants A, M and H and the exact length in (C). -/
def vol (I : Datum) := ballVol (speed I+1)
def force (I : Datum) := 1 + 4*Real.pi*vol I*height I
def slope (I : Datum) := 2 + 4*Real.pi*vol I*height I + 8*Real.pi*vol I*grad I
def lengthOf (M H : ℝ) :=
  min (1/(2*M)) (min (Real.log 2/(2*(1+H))) (1/(8*Real.sqrt H)))
def T₀ (I : Datum) := lengthOf (force I) (slope I)

lemma vol_pos (I : Datum) : 0 < vol I := by
  have := speed_nn I
  unfold vol ballVol
  positivity

lemma force_one (I : Datum) : 1 ≤ force I := by
  have := height_pos I
  have := vol_pos I
  unfold force
  exact le_add_of_nonneg_right (by positivity)

lemma force_pos (I : Datum) : 0 < force I := zero_lt_one.trans_le (force_one I)

lemma slope_two (I : Datum) : 2 ≤ slope I := by
  have := vol_pos I
  have := height_pos I
  have := grad_pos I
  unfold slope
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma slope_pos (I : Datum) : 0 < slope I := zero_lt_two.trans_le (slope_two I)

lemma positive (I : Datum) : 0 < T₀ I := by
  have := force_pos I
  have := slope_pos I
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold T₀ lengthOf
  positivity

lemma half (I : Datum) : T₀ I ≤ 1/2 := by
  have := force_one I
  exact le_trans (min_le_left ..) (one_div_le_one_div_of_le (by norm_num) (by linarith))

lemma inc (ht : t ≤ T₀ I) : force I*t ≤ 1/2 := by
  have e := (le_div_iff₀ (show 0 < 2*force I by have := force_pos I; positivity)).mp
    (ht.trans (min_le_left ..))
  linarith

lemma log_bound (ht : t ≤ T₀ I) : (1+slope I)*t ≤ Real.log 2 / 2 := by
  have e := (le_div_iff₀ (show 0 < 2*(1+slope I) by have := slope_pos I; positivity)).mp
    (ht.trans ((min_le_right ..).trans (min_le_left ..)))
  linarith

lemma improve (ht : t ≤ T₀ I) :
    grad I * Real.exp ((1+slope I)*t) ≤ Real.sqrt 2*grad I := by
  rw [mul_comm (grad I),Real.sqrt_eq_rpow,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [log_bound ht]))
    (grad_pos I).le

lemma strict_grad (I : Datum) : Real.sqrt 2*grad I < 2*grad I :=
  mul_lt_mul_of_pos_right (by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]) (grad_pos I)

lemma square (ht : t ≤ T₀ I) (hp : 0 ≤ t) : slope I*t^2 ≤ 1/64 := by
  have u := slope_pos I
  have e := (le_div_iff₀ (show 0 < 8*Real.sqrt (slope I) by positivity)).mp
    (ht.trans ((min_le_right ..).trans (min_le_right ..)))
  have s := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,mul_pow,Real.sq_sqrt u.le] at s
  linarith

open RoughFieldData Picard.Box

lemma spatial_lip (P : Density T) (ht : t ∈ Icc 0 T) (x y : R3) :
    ‖selfField P.f t x - selfField P.f t y‖ ≤ P.M * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (P.de t ht z).hasFDerivWithinAt) (fun z _ => P.bj t ht z)
    convex_univ (mem_univ y) (mem_univ x)

/-- The unrestricted characteristic requires no smallness condition
on the time integral of the field. -/
def canonical (P : Density T) : RoughSpatialField where
  value := RoughFieldData.extend T (selfField P.f)
  spatial := RoughFieldData.extend T P.J
  bound := P.M
  lip := P.M
  remainder := P.M
  bound_nonneg := (show 0 ≤ P.M from le_max_left ..)
  lip_nonneg := (show 0 ≤ P.M from le_max_left ..)
  remainder_nonneg := (show 0 ≤ P.M from le_max_left ..)
  measurable_value := measurable_extend P.ce
  measurable_spatial := measurable_extend P.cj
  value_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using P.be t ht x
    · simpa [RoughFieldData.extend,ht] using (show 0 ≤ P.M from le_max_left ..)
  value_lipschitz t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using spatial_lip P ht x y
    · simpa [RoughFieldData.extend,ht] using mul_nonneg (show 0 ≤ P.M from le_max_left ..) (norm_nonneg (x-y))
  spatial_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using P.bj t ht x
    · simpa [RoughFieldData.extend,ht] using (show 0 ≤ P.M from le_max_left ..)
  spatial_taylor t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simp only [RoughFieldData.extend,ite_eq_left ht,sq,← mul_assoc]
      apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (P.de t ht z).hasFDerivWithinAt) _
        (convex_closedBall x ‖y-x‖) (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall,dist_eq_norm])
      intro z hz
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ => (P.dj t ht u).hasFDerivWithinAt) (fun u _ => P.bh t ht u)
        convex_univ (mem_univ x) (mem_univ z)
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact h.trans (mul_le_mul_of_nonneg_left hz (show 0 ≤ P.M from le_max_left ..))
    · simpa [RoughFieldData.extend,ht] using mul_nonneg (show 0 ≤ P.M from le_max_left ..) (sq_nonneg ‖y-x‖)


lemma mild (P : Density T) : Mild (P.f 0) P.c₀ P.cf T P.f := by
  have eq : C11.shift P 0 = P.f := by funext t; change P.f (0+t) = P.f t; rw [zero_add]
  simpa only [eq] using C11.shifted P (s:=0) (d:=T) le_rfl (by simp) le_rfl le_rfl

def trajectories (P : Density T) (hs : s ∈ Icc 0 T) :
    RoughIntegralFlow 0 T s (vector P.f) where
  atPhase := ((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
  continuousOn := ((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).continuousOn
  equation z t ht := by
    rw [((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).equation z t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    simp [RoughSpatialField.phase,vector,canonical,RoughFieldData.extend,uIcc_subset_Icc hs ht hr]

lemma preserves (P : Density T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (fun z => (trajectories P hs).atPhase z t) volume volume := by
  apply (canonical P).flow_measurePreserving hs ht (g:=fun _ => 0) (integrableOn_zero)
  intro r hr x u v
  simpa [canonical,RoughFieldData.extend,hr] using P.sym r hr x u v

open Picard.Box

lemma along (P : Density T) (hs : s ∈ Icc 0 T) (z : PhasePoint)
    (ht : t ∈ Icc 0 T) : P.f t ((trajectories P hs).atPhase z t) = P.f s z := by
  have h := mild P
  have e := (trajectories P hs).restart (h.toBox.flow hs) hs hs
    (kp P.c₀ P.cf).le h.toBox.vi h.toBox.vlip z ht
  rw [(trajectories P hs).initial hs] at e
  rw [← e]
  exact h.along hs z t ht

lemma from_initial (P : Density T) (ht : t ∈ Icc 0 T)
    (h : P.f 0 = I.p) (z : PhasePoint) :
    P.f t z = I.p ((trajectories P ht).atPhase z 0) := by
  rw [← h]
  exact (along P ht z (show 0 ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩)).symm

lemma uniform (P : Density T) (ht : t ∈ Icc 0 T)
    (h : P.f 0 = I.p) (z : PhasePoint) : P.f t z ≤ height I := by
  rw [from_initial P ht h]
  exact height_bound _ _

lemma mass_one (P : Density T) (ht : t ∈ Icc 0 T) :
    (∫ z, P.f t z) = 1 := by
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hp := preserves P o ht
  have e := hp.lintegral_comp (P.jet.slice ht).measurable.ennreal_ofReal
  have := P.prob
  have h : (∫⁻ z, ENNReal.ofReal (P.f 0 z)) = 1 := by
    simpa only [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      using (measure_univ (μ:=phaseDensity (P.f 0)))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (P.nonneg t ht))
    (P.jet.slice ht).aestronglyMeasurable,← e]
  simp_rw [along P o _ ht,h,ENNReal.toReal_one]

lemma density_int (P : Density T) (ht : t ∈ Icc 0 T) : Integrable (P.f t) :=
  Integrable.of_integral_ne_zero (by rw [mass_one P ht]; norm_num)

lemma flow_joint (P : Density T) (hs : s ∈ Icc 0 T) :
    Continuous (fun p : Icc 0 T × PhasePoint =>
      (trajectories P hs).atPhase p.2 p.1) := by
  have h := (canonical P).continuous_transport (a:=0) (b:=T)
    (g:=fun _ => 0) integrableOn_zero
  let ι (p : Icc 0 T × PhasePoint) : Icc 0 T × PhasePoint × Icc 0 T :=
    (⟨s,hs⟩,p.2,p.1)
  have c : Continuous ι := continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  simpa only [Function.comp_def,ι,RoughSpatialField.transport,trajectories] using h.comp c

end
end CoulombR12.Window
