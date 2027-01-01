import CoulombR12.Classical.WindowFlow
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


def spatialD (P : Density T) (t : ℝ) (x v : R3) := (P.phaseD t (x,v)).comp incX
def slab (P : Density T) :=
  (closedBall (0:R3) P.c₀).indicator (fun _ => P.cf)

lemma slab_int (P : Density T) : Integrable (slab P) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
    measurableSet_closedBall

lemma spatial_cont (P : Density T) (ht : t ∈ Icc 0 T) :
    Continuous (uncurry (spatialD P t)) := by
  exact (P.jetD.slice ht).clm_comp continuous_const

lemma spatial_le (P : Density T) (ht : t ∈ Icc 0 T) (x v : R3) :
    ‖spatialD P t x v‖ ≤ slab P v := by
  have b : ‖spatialD P t x v‖ ≤ ‖P.phaseD t (x,v)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have e : ‖incX u‖ = ‖u‖ := by
      change ‖(u,(0:R3))‖ = _
      simp [Prod.norm_def]
    exact (P.phaseD t (x,v)).le_opNorm (incX u) |>.trans_eq (by rw [e])
  refine b.trans ?_
  by_cases h : v ∈ closedBall (0:R3) P.c₀
  · rw [slab,indicator_of_mem h]
    exact P.derivBound _ ht _
  · have a : P.phaseD t (x,v) = 0 := by
      by_contra ne
      exact h (mem_closedBall_zero_iff.mpr ((norm_snd_le (x,v)).trans
        (P.jetD.supp _ ht _ ne)))
    rw [slab,indicator_of_notMem h,a,norm_zero]

lemma spatial_int (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (spatialD P t x) :=
  (slab_int P).mono'
    ((spatial_cont P ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (spatial_le P ht x))

lemma velocity_int (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun v : R3 => P.f t (x,v)) := by
  refine ((P.jet.slice ht).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 P.c₀) ?_
  intro v hv
  exact mem_closedBall_zero_iff.mpr ((norm_snd_le (x,v)).trans (P.jet.supp _ ht _ hv))

lemma rho_supp (P : Density T) (ht : t ∈ Icc 0 T) {x : R3}
    (ne : rho (P.f t) x ≠ 0) : ‖x‖ ≤ P.c₀ := by
  by_contra! h
  have e (v : R3) : P.f t (x,v) = 0 :=
    by_contra fun q => h.not_ge ((norm_fst_le (x,v)).trans (P.jet.supp _ ht _ q))
  exact ne (by simp [rho,e])

lemma rho_derivative (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (rho (P.f t)) (∫ v : R3, spatialD P t x v) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x v : R3 => P.f t (x,v)) (F':=spatialD P t) univ_mem
    (Eventually.of_forall fun y => (velocity_int P ht y).1) (velocity_int P ht x)
    (spatial_int P ht x).1 (Eventually.of_forall fun v y _ => spatial_le P ht y v)
    (slab_int P) (Eventually.of_forall fun v y _ => ?_)
  have a : HasFDerivAt (fun x : R3 => (x,v)) incX y :=
    (hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const _ _)
  exact (P.phaseDeriv t ht _).comp y a

lemma rho_c1 (P : Density T) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (rho (P.f t)) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (rho_derivative P ht x).differentiableAt,?_⟩
  rw [show fderiv ℝ (rho (P.f t)) = fun x => ∫ v, spatialD P t x v from
    funext fun x => (rho_derivative P ht x).fderiv]
  refine continuous_of_dominated (fun x => (spatial_int P ht x).1)
    (fun x => Eventually.of_forall fun v => spatial_le P ht x v) (slab_int P) ?_
  exact Eventually.of_forall fun v =>
    (spatial_cont P ht).comp (continuous_id.prodMk continuous_const)

lemma drho (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    fderiv ℝ (rho (P.f t)) x u = ∫ v, P.phaseD t (x,v) (u,0) := by
  rw [(rho_derivative P ht x).fderiv,ContinuousLinearMap.integral_apply (spatial_int P ht x)]
  rfl

lemma rho_shift (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasCompactSupport (fun y => rho (P.f t) (x-y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x P.c₀) ?_
  intro y hy
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact rho_supp P ht hy

structure Trial (I : Datum) (P : Density T) (t : ℝ) : Prop where
  support : ∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ speed I+1
  derivative : ∀ z, dn (P.phaseD t z) ≤ 2*grad I

lemma trial_int {f : R3 → ℝ} (supp : ∀ v, f v ≠ 0 → ‖v‖ ≤ speed I + 1)
    (b : ∀ v, ‖f v‖ ≤ C) : ‖∫ v, f v‖ ≤ C * vol I := by
  have p := speed_nn I
  have i := isCompact_closedBall (0:R3) (speed I+1)
  have h := norm_setIntegral_le_of_norm_le_const i.measure_lt_top
    (f:=f) (μ:=volume) (C:=C) (fun v _ => b v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv =>
    by_contra fun ne => hv (mem_closedBall_zero_iff.mpr (supp v ne))),
    ball_measure (by positivity)] at h
  exact h

lemma rho_nn (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    0 ≤ rho (P.f t) x := integral_nonneg fun _ => P.nonneg _ ht _

lemma rho_high (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x : R3) :
    ‖rho (P.f t) x‖ ≤ vol I * height I := by
  rw [mul_comm]
  refine trial_int (fun y => v.support (x,y)) (fun y => ?_)
  rw [Real.norm_of_nonneg (P.nonneg _ ht _)]
  exact uniform P ht h _

lemma rho_diff (ht : t ∈ Icc 0 T) (v : Trial I P t) (x y : R3) :
    ‖rho (P.f t) x - rho (P.f t) y‖ ≤ (2*vol I*grad I)*‖x-y‖ := by
  have e := slope_of_grad (P.phaseDeriv t ht) v.derivative
  rw [rho,rho,← integral_sub (velocity_int P ht x) (velocity_int P ht y)]
  refine (trial_int (I:=I) (fun u ne => ?_) (e.space x y)).trans_eq (by ring)
  by_cases a : P.f t (x,u) = 0
  · exact v.support (y,u) (fun he => ne (by simp [a,he]))
  exact v.support (x,u) a

lemma rho_grad (ht : t ∈ Icc 0 T) (v : Trial I P t) (x : R3) :
    ‖fderiv ℝ (rho (P.f t)) x‖ ≤ 2*vol I*grad I := by
  have := grad_pos I
  have := vol_pos I
  have h : LipschitzWith ⟨2*vol I*grad I,by positivity⟩ (rho (P.f t)) :=
    lipschitzWith_iff_norm_sub_le.mpr (rho_diff ht v)
  exact (((rho_c1 P ht).differentiable one_ne_zero x).hasFDerivAt).le_of_lipschitz h

set_option synthInstance.maxSize 8192

def conv (P : Density T) (t : ℝ) (x y : R3) :=
  rho (P.f t) (x-y) • coulombK y

def dconv (P : Density T) (t : ℝ) (x u y : R3) :=
  fderiv ℝ (rho (P.f t)) (x-y) u • coulombK y

lemma spatial_field (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (conv P t x) ∧ selfField P.f t x = ∫ y, conv P t x y := by
  let h := term scalarK P.f t x
  have i : Integrable h (volume.prod volume) := P.jet.int scalarK ht x
  have e : conv P t x = fun y : R3 => ∫ v : R3, h (y,v) := by
    funext y
    change (∫ v, P.f t (x-y,v)) • coulombK y = ∫ v, P.f t (x-y,v) • coulombK y
    rw [integral_smul_const]
  rw [e,selfField_eq]
  exact ⟨i.integral_prod_left,integral_prod h i⟩

lemma spatial_jacobian (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    Integrable (dconv P t x u) ∧ P.J t x u = ∫ y, dconv P t x u y := by
  let h := term (liftK scalarK) P.phaseD t x
  have i : Integrable h (volume.prod volume) := P.jetD.int _ ht x
  have e : dconv P t x u = fun y : R3 => ∫ v : R3, h (y,v) u := by
    funext y
    rw [dconv,drho P ht]
    rw [← integral_smul_const]
    rfl
  rw [e]
  have j := i.apply_continuousLinearMap u
  refine ⟨j.integral_prod_left,?_⟩
  change (∫ z, h z ∂volume.prod volume) u = _
  rw [ContinuousLinearMap.integral_apply i,integral_prod _ j]

def far (P : Density T) (t : ℝ) (x u y : R3) :=
  rho (P.f t) (x-y) • fderiv ℝ coulombK y u

lemma conv_c (P : Density T) (ht : t ∈ Icc 0 T) (x : R3)
    {y : R3} (ne : y ≠ 0) : ContDiffAt ℝ 1 (conv P t x) y :=
  ((rho_c1 P ht).contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id)).smul (kernel_C ne)

lemma conv_diff (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3)
    {y : R3} (ne : y ≠ 0) :
    fderiv ℝ (conv P t x) y u = far P t x u y - dconv P t x u y := by
  have a := ((rho_c1 P ht).differentiable one_ne_zero (x-y)).hasFDerivAt
  have b := (kernel_C ne).differentiableAt one_ne_zero
  have r : HasFDerivAt (fun w : R3 => x-w) (-ContinuousLinearMap.id ℝ R3) y := by
    simpa using (hasFDerivAt_id (𝕜:=ℝ) y).const_sub x
  have j := ((a.comp y r).fun_smul b.hasFDerivAt).fderiv
  change fderiv ℝ (conv P t x) y = _ at j
  rw [j]
  change far P t x u y + fderiv ℝ (rho (P.f t)) (x-y) (-u) • coulombK y = _
  rw [map_neg,neg_smul,← sub_eq_add_neg]
  rfl

lemma conv_supp (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasCompactSupport (conv P t x) :=
  (rho_shift P ht x).smul_right

lemma far_integrable (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    IntegrableOn (far P t x u) outsideBall := by
  have c : ∀ y ≠ 0, ContinuousAt (far P t x u) y := by
    intro y ne
    have e : Continuous (fun w => rho (P.f t) (x-w)) :=
      (rho_c1 P ht).continuous.comp (continuous_const.sub continuous_id)
    exact e.continuousAt.smul
      (((kernel_C ne).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  exact outside_int c (rho_shift P ht x).smul_right

lemma rho_mass (P : Density T) (ht : t ∈ Icc 0 T) :
    (∫ x, rho (P.f t) x) = 1 := by
  have u : Integrable (P.f t) (volume.prod volume) := density_int P ht
  exact (integral_prod (P.f t) u).symm.trans (mass_one P ht)

lemma rho_integrable (P : Density T) (ht : t ∈ Icc 0 T) :
    Integrable (rho (P.f t)) :=
  Integrable.of_integral_ne_zero (by rw [rho_mass P ht]; norm_num)

lemma rho_shift_int (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun y => rho (P.f t) (x-y)) :=
  ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding).mpr (rho_integrable P ht)

lemma rho_shift_mass (P : Density T) (ht : t ∈ Icc 0 T) (x : R3) :
    (∫ y, rho (P.f t) (x-y)) = 1 := by
  rw [(Measure.measurePreserving_sub_left volume x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (rho (P.f t)),rho_mass P ht]

lemma split_integral {f : R3 → R3} (i : Integrable f) :
    (∫ y, f y) = (∫ y in Metric.ball 0 1, f y) + ∫ y in outsideBall, f y := by
  have h : (Metric.ball (0:R3) 1)ᶜ =ᵐ[volume] outsideBall := by
    have e : ∀ᵐ y : R3, y ∉ sphere 0 1 := by
      simp only [ae_iff,not_not,Set.ofPred_mem_eq,Measure.addHaar_sphere]
    filter_upwards [e] with y hy
    simp only [mem_sphere_zero_iff_norm] at hy
    simp only [mem_compl_iff,mem_ball_zero_iff,not_lt,outsideBall,mem_ofPred_eq]
    exact ⟨fun a => lt_of_le_of_ne a (fun q => hy q.symm), fun a => a.le⟩
  rw [← setIntegral_congr_set h]
  exact (integral_add_compl measurableSet_ball i).symm

lemma inner_estimate {f : R3 → R3} (dom : ∀ y, ‖f y‖ ≤ C*‖coulombK y‖) :
    ‖∫ y in Metric.ball 0 1, f y‖ ≤ C*(4*Real.pi) := by
  have j : IntegrableOn (fun y => ‖coulombK y‖) (Metric.ball (0:R3) 1) :=
    Integrable.of_integral_ne_zero (by rw [polar_unit]; positivity)
  refine (norm_integral_le_of_norm_le (j.const_mul C) (Eventually.of_forall dom)).trans_eq ?_
  rw [integral_const_mul,polar_unit]

lemma outer_estimate {f : R3 → R3} (ht : t ∈ Icc 0 T) (cp : 0 ≤ C) (x : R3)
    (dom : ∀ y ∈ outsideBall, ‖f y‖ ≤ C*rho (P.f t) (x-y)) :
    ‖∫ y in outsideBall, f y‖ ≤ C := by
  have j := (rho_shift_int P ht x).const_mul C
  have nn : ∀ y, 0 ≤ C*rho (P.f t) (x-y) := fun y => mul_nonneg cp (rho_nn P ht _)
  refine (norm_integral_le_of_norm_le j.integrableOn
    ((ae_restrict_iff' exterior_m).mpr (Eventually.of_forall dom))).trans ?_
  refine (setIntegral_le_integral j (Eventually.of_forall nn)).trans_eq ?_
  rw [integral_const_mul,rho_shift_mass P ht x,mul_one]

def boundary (P : Density T) (t : ℝ) (x u : R3) :=
  ∫ θ : Sphere₂, ⟪(θ:R3),u⟫ • conv P t x θ ∂surface

lemma boundary_term (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    (∫ y in outsideBall, dconv P t x u y) =
      boundary P t x u + ∫ y in outsideBall, far P t x u y := by
  have j := exterior_parts (f:=conv P t x)
    (fun _ h => (conv_c P ht _ h).differentiableAt one_ne_zero)
    (fun _ h => (conv_c P ht _ h).continuousAt_fderiv one_ne_zero)
    (conv_supp P ht x) u
  have e : EqOn (fun y => fderiv ℝ (conv P t x) y u)
      (fun y => far P t x u y - dconv P t x u y) outsideBall :=
    fun _ h => conv_diff P ht x u (norm_pos_iff.mp (zero_lt_one.trans h))
  rw [setIntegral_congr_fun exterior_m e,integral_sub (far_integrable P ht x u)
    (spatial_jacobian P ht x u).1.integrableOn] at j
  change _ - _ = -boundary P t x u at j
  have q := congrArg Neg.neg j
  rw [neg_sub,neg_neg] at q
  exact sub_eq_iff_eq_add.mp q

/-- The three-term formula in the proof of (l:window), applied to any
direction u. Here K is the actual Coulomb kernel on R³. -/
theorem three_terms (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    fderiv ℝ (selfField P.f t) x u =
      (∫ y in Metric.ball (0:R3) 1, fderiv ℝ (rho (P.f t)) (x-y) u • coulombK y) +
      (∫ θ : Sphere₂, ⟪(θ:R3),u⟫ • (rho (P.f t) (x-θ) • coulombK θ) ∂surface) +
      (∫ y in outsideBall, rho (P.f t) (x-y) • fderiv ℝ coulombK y u) := by
  obtain ⟨i,e⟩ := spatial_jacobian P ht x u
  rw [(P.de _ ht _).fderiv,e,split_integral i,boundary_term P ht x u,← add_assoc]
  rfl

lemma force_bound (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x : R3) :
    ‖selfField P.f t x‖ ≤ force I := by
  obtain ⟨i,e⟩ := spatial_field P ht x
  rw [e,split_integral i]
  have j : ∀ y, ‖conv P t x y‖ ≤ vol I*height I*‖coulombK y‖ := by
    intro y
    rw [conv,norm_smul]
    exact mul_le_mul_of_nonneg_right (rho_high ht h v _) (norm_nonneg _)
  have m : ∀ y ∈ outsideBall, ‖conv P t x y‖ ≤ 1*rho (P.f t) (x-y) := by
    intro y hy
    have r := rho_nn P ht (x-y)
    rw [conv,norm_smul,Real.norm_of_nonneg r,norm_coulombK,one_mul]
    exact mul_le_of_le_one_right r (inv_le_one_of_one_le₀ (one_le_pow₀ hy.out.le))
  refine (norm_add_le ..).trans ((add_le_add (inner_estimate j)
    (outer_estimate ht zero_le_one x m)).trans_eq ?_)
  unfold force
  ring

lemma boundary_bound (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x u : R3) :
    ‖boundary P t x u‖ ≤ ‖u‖*(vol I*height I)*(4*Real.pi) := by
  rw [← surface_mass]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall ?_
  intro θ
  rw [norm_smul,Real.norm_eq_abs,conv,norm_smul,norm_coulombK,unit_norm,one_pow,inv_one,mul_one]
  exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by rw [unit_norm,one_mul]))
    (rho_high ht h v _) (norm_nonneg _) (norm_nonneg _)

lemma near_bound (ht : t ∈ Icc 0 T) (v : Trial I P t) (x u : R3) :
    ‖∫ y in Metric.ball 0 1, dconv P t x u y‖ ≤ 2*vol I*grad I*‖u‖*(4*Real.pi) := by
  apply inner_estimate
  intro y
  rw [dconv,norm_smul]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ (rho (P.f t)) (x-y)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (rho_grad ht v _) (norm_nonneg _))) (norm_nonneg _)

lemma far_bound (P : Density T) (ht : t ∈ Icc 0 T) (x u : R3) :
    ‖∫ y in outsideBall, far P t x u y‖ ≤ 2*‖u‖ := by
  refine outer_estimate (P:=P) ht (by positivity) x ?_
  intro y hy
  have r := rho_nn P ht (x-y)
  rw [far,norm_smul,Real.norm_of_nonneg r,mul_comm]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ coulombK y).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (kernel_cap hy.out.le) (norm_nonneg _))) r

lemma operator_bound (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) (x : R3) :
    ‖fderiv ℝ (selfField P.f t) x‖ ≤ slope I := by
  apply ContinuousLinearMap.opNorm_le_bound _ (slope_pos I).le
  intro u
  rw [three_terms P ht x u]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (near_bound ht v x u) (boundary_bound ht h v x u))) (far_bound P ht x u)).trans_eq ?_)
  unfold slope
  ring

lemma slope_bound (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) :
    P.D₀ t ≤ slope I := ciSup_le (operator_bound ht h v)

end
end CoulombR12.Window
