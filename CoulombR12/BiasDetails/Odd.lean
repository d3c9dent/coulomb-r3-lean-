import CoulombR3.Section1.ProbeConcentration

/-! The signed omission error per velocity. Reflection removes the constant density and yields two powers of the cutoff radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BiasDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b d : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def inside (x : R3) (d : ℝ) : Set R3 := {y | ‖x-y‖ < d}

theorem measurable_inside (x : R3) (d : ℝ) : MeasurableSet (inside x d) :=
  measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const

/-- Reflect in the centre. The value at the centre itself is harmless. -/
theorem odd (x : R3) (d : ℝ) : (∫ y in inside x d, coulombK (x-y)) = 0 := by
  let f := (inside x d).indicator (fun y => coulombK (x-y))
  have e := (Measure.measurePreserving_sub_left volume (x+x)).integral_comp
    (MeasurableEquiv.subLeft (x+x)).measurableEmbedding f
  have c : (fun y => f (x+x-y)) = fun y => -f y := by
    ext y : 1
    have a : x-(x+x-y) = -(x-y) := by abel
    simp only [f,Set.indicator,inside,mem_ofPred_eq,a,norm_neg,coulombK_neg]
    split <;> simp
  change (∫ y, f (x+x-y)) = ∫ y, f y at e
  rw [c,integral_neg] at e
  rw [←integral_indicator (measurable_inside x d)]
  have h : (2:ℝ) • (∫ y, f y) = 0 := by
    rw [two_smul,←neg_eq_iff_add_eq_zero]
    exact e
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem slice (ht : t ∈ Icc 0 B.T) (x w : R3) (dp : 0 < d) :
    ‖∫ y in inside x d, B.f t (y,w) • coulombK (x-y)‖ ≤
      (64 * unitBallVolumeR3 * B.Cf) * d^2 := by
  obtain ⟨h,l⟩ := setIntegral_inv_norm_sq_ball_zero_le x dp
  have ci : IntegrableOn (fun y => coulombK (x-y)) (inside x d) volume := by
    exact h.mono' (measurable_coulombK.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => (norm_coulombK _).le)
  have fi : IntegrableOn (fun y => B.f t (y,w) • coulombK (x-y)) (inside x d) volume := by
    refine (h.const_mul B.Cf).mono' (((B.hf_meas t).comp (measurable_id.prodMk measurable_const)).smul
      (measurable_coulombK.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (B.hf_nonneg t ht _),norm_coulombK]
    exact mul_le_mul_of_nonneg_right (B.hf_bound t ht _) (by positivity)
  have z : (∫ y in inside x d, B.f t (x,w) • coulombK (x-y)) = 0 := by
    rw [integral_smul,odd,smul_zero]
  have ki : IntegrableOn (fun y => B.f t (x,w) • coulombK (x-y)) (inside x d) volume :=
    ci.smul (B.f t (x,w))
  rw [←sub_zero (∫ y in inside x d, B.f t (y,w) • coulombK (x-y)),← z,
    ←integral_sub fi ki]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine le_trans (integral_mono_ae (fi.sub ki).norm
    (h.const_mul (B.Cf*d)) ?_) ?_
  · filter_upwards [ae_restrict_mem (measurable_inside x d)] with y hy
    rw [←sub_smul,norm_smul,norm_coulombK,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (B.hf_lip t ht _ _).trans (mul_le_mul_of_nonneg_left ?_ B.hCf.le)
    simpa [Prod.norm_def,norm_sub_rev y x] using (show ‖x-y‖ ≤ d from le_of_lt hy)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left l (mul_nonneg B.hCf.le dp.le)).trans_eq (by ring)

end
end CoulombR12.BiasDetails
