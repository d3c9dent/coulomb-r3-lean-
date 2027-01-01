import CoulombR12.BiasDetails.Phase

/-! The sharp O(hR^2) signed-mean bound for each sample, without a bound on the probe's position or velocity. -/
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

open CharacteristicSample

theorem mean_int (S : CharacteristicSample B n Ω) (j : Fin n)
    (sub : Icc a b ⊆ Icc 0 B.T) (rp : 0 < R)
    (x : ContinuousOn X (Icc a b)) (v : ContinuousOn V (Icc a b)) :
    IntegrableOn (fun t =>
      ∫ z, probeFieldCutIntegrandPhase X V R t z ∂phaseDensity (B.f t)) (Icc a b) volume := by
  have := S.hP
  let Y := extendByZero X a b
  let U := extendByZero V a b
  have m := measurable_probeFieldCutIntegrand S Y U j R
    (measurable_extendByZero x) (measurable_extendByZero v)
  have i : Integrable (probeFieldCutIntegrand S Y U j R)
      (S.P.prod (volume.restrict (Icc a b))) :=
    .of_bound m.aestronglyMeasurable (R^2)⁻¹
      (Eventually.of_forall fun p => norm_probeFieldCutIntegrand_le S Y U j rp p)
  refine i.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [←integral_probeFieldCutIntegrand_eq_phaseDensity S X V j R (sub ht)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    simp [probeFieldCutIntegrand,probeR,probeD,probeB,Y,U,extendByZero,ht]
    rfl)

/-- The vector-valued fourth component, before projection onto coordinates.
The length estimate also holds on the degenerate interval. -/
theorem mean (S : CharacteristicSample B n Ω) (j : Fin n)
    (ab : a ≤ b) (sub : Icc a b ⊆ Icc 0 B.T) (rp : 0 < R)
    (x : ContinuousOn X (Icc a b)) (v : ContinuousOn V (Icc a b)) :
    ‖(∫ ω, probeFieldVar B X V R (Icc a b) (S.Z j ω) ∂S.P) -
      (∫ t in Icc a b, B.E t (X t))‖ ≤ (b-a) * price B * R^2 := by
  have i := mean_int S j sub rp x v
  have c : ContinuousOn (fun t => B.E t (X t)) (Icc a b) :=
    B.hE_cont.comp (continuousOn_id.prodMk x) (fun _ ht => ⟨sub ht,mem_univ _⟩)
  have e : (∫ ω, probeFieldVar B X V R (Icc a b) (S.Z j ω) ∂S.P) =
      (∫ t in Icc a b, ∫ z, probeFieldCutIntegrandPhase X V R t z ∂phaseDensity (B.f t)) :=
    integral_probeFieldIntegral_swap_phase S X V j R ab sub rp x v
  rw [e,←integral_sub i (c.integrableOn_compact isCompact_Icc)]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const (price B * R^2)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact phase (sub ht) X V rp
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ab,mul_assoc]

theorem signed (S : CharacteristicSample B n Ω) (j : Fin n)
    (ab : a ≤ b) (sub : Icc a b ⊆ Icc 0 B.T) (rp : 0 < R)
    (x : ContinuousOn X (Icc a b)) (v : ContinuousOn V (Icc a b))
    (short : b-a ≤ 2*probeH n) :
    ‖(∫ ω, probeFieldVar B X V R (Icc a b) (S.Z j ω) ∂S.P) -
      (∫ t in Icc a b, B.E t (X t))‖ ≤ 2 * price B * probeH n * R^2 := by
  refine (mean S j ab sub rp x v).trans ?_
  rw [mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right short (price_nn B)) (sq_nonneg _)

end
end CoulombR12.BiasDetails
