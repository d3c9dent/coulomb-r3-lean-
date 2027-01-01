import CoulombR12.SingularMoment.Radial

/-! Disintegration for compact C¹,¹ densities, adapting ATG Section4.WarmConditional and WarmDisintegration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Section2.Particles
open CoulombR3.Section4.InitialWindow (rho)
open CoulombR3.Section4.Averages
open CoulombR12.Window (speed speed_nn speed_bound occupied rho_c1)
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace InnerProductSpace Interval ContDiff
variable {n k : ℕ} {r R b p s t u M : ℝ} {i j : Fin n}
    {x₀ y₀ v₀ w₀ : R3} {I : Datum} {z : PhasePoint}

def conditional (I : Datum) (x v : R3) := I.p (x,v) / rho I.p x

lemma slice_cont (I : Datum) (x : R3) : Continuous (fun v : R3 => I.p (x,v)) :=
  I.c1.continuous.comp (continuous_const.prodMk continuous_id)

lemma slice_compact (I : Datum) (x : R3) : HasCompactSupport (fun v : R3 => I.p (x,v)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (speed I))
    (fun _ hv => mem_closedBall_zero_iff.mpr (speed_bound (I:=I) (z:=(x,_)) hv))

lemma slice_int (I : Datum) (x : R3) : Integrable (fun v : R3 => I.p (x,v)) :=
  (slice_cont I x).integrable_of_hasCompactSupport (slice_compact I x)

lemma density_cont (I : Datum) : Continuous (rho I.p) := by
  rw [← I.solution_initial]
  exact (rho_c1 I.solution (show (0:ℝ) ∈ Icc 0 I.time from ⟨le_rfl,I.positive.le⟩)).continuous

lemma density_nn (I : Datum) (x : R3) : 0 ≤ rho I.p x :=
  integral_nonneg (fun _ => I.nn _)

lemma density_pos (I : Datum) (x : R3) :
    0 < rho I.p x ↔ ∃ v : R3, 0 < I.p (x,v) := by
  constructor
  · intro p
    by_contra! h
    have a (v : R3) := le_antisymm (h v) (I.nn _)
    simp only [rho,a,integral_zero,lt_self_iff_false] at p
  · rintro ⟨v,p⟩
    exact (slice_cont I x).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (slice_compact I x) (fun _ => I.nn _) (x:=v) p.ne'

lemma factorization (I : Datum) (x v : R3) : I.p (x,v) = rho I.p x * conditional I x v := by
  by_cases p : 0 < rho I.p x
  · exact (mul_div_cancel₀ _ p.ne').symm
  · have e := le_antisymm (not_lt.mp p) (density_nn I x)
    have q : ¬ 0 < I.p (x,v) := fun h => p ((density_pos I x).mpr ⟨v,h⟩)
    rw [e,zero_mul]
    exact le_antisymm (not_lt.mp q) (I.nn _)

lemma conditional_cont (I : Datum) (x : R3) : Continuous (conditional I x) :=
  (slice_cont I x).div_const _

lemma conditional_nn (I : Datum) (x v : R3) : 0 ≤ conditional I x v :=
  div_nonneg (I.nn _) (density_nn _ _)

lemma conditional_mass (I : Datum) (h : 0 < rho I.p x₀) :
    (∫ v, conditional I x₀ v) = 1 := by
  unfold conditional
  rw [integral_div]
  exact div_self h.ne'

theorem open_ball (I : Datum) (h : 0 < rho I.p x₀) :
    ∃ v : R3, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ w ∈ Metric.ball v r, c < conditional I x₀ w :=
  Warm.open_ball I.c1.continuous I.nn h

def position (I : Datum) : Measure R3 := (phaseDensity I.p).map Prod.fst

def fiber (I : Datum) (x : R3) : Measure R3 :=
  volume.withDensity (fun v => ENNReal.ofReal (conditional I x v))

lemma joint (I : Datum) {g : PhasePoint → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ z, g z ∂phaseDensity I.p) =
      ∫⁻ x : R3, ∫⁻ v : R3, ENNReal.ofReal (I.p (x,v)) * g (x,v) := by
  have p := I.c1.continuous.measurable.ennreal_ofReal
  rw [phaseDensity,lintegral_withDensity_eq_lintegral_mul _ p m,Measure.volume_eq_prod R3 R3]
  exact lintegral_prod _ (p.mul m).aemeasurable

lemma position_integral (I : Datum) {g : R3 → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ x, g x ∂position I) = ∫⁻ x, ENNReal.ofReal (rho I.p x) * g x := by
  rw [position,lintegral_map m measurable_fst,joint I (g:=fun z => g z.1) (m.comp measurable_fst)]
  apply lintegral_congr
  intro x
  dsimp only
  rw [lintegral_mul_const _ ((slice_cont I x).measurable.ennreal_ofReal),
    rho,ofReal_integral_eq_lintegral_ofReal (slice_int I x)
      (Eventually.of_forall fun v => I.nn (x,v))]

lemma position_eq (I : Datum) :
    position I = volume.withDensity (fun x => ENNReal.ofReal (rho I.p x)) := by
  ext s hs
  rw [← lintegral_indicator_one hs,position_integral I (g:=s.indicator 1) (measurable_const.indicator hs),
    withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [h]

lemma fiber_probability (I : Datum) (h : 0 < rho I.p x₀) : IsProbabilityMeasure (fiber I x₀) := by
  constructor
  have i : Integrable (conditional I x₀) := (slice_int I x₀).div_const _
  rw [fiber,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall (conditional_nn _ _)),
    conditional_mass I h,ENNReal.ofReal_one]

theorem disintegrate (I : Datum) {g : PhasePoint → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ z, g z ∂phaseDensity I.p) =
      ∫⁻ x, ∫⁻ v, g (x,v) ∂fiber I x ∂position I := by
  have j (x : R3) : (∫⁻ v, g (x,v) ∂fiber I x) =
      ∫⁻ v, ENNReal.ofReal (conditional I x v)*g (x,v) :=
    lintegral_withDensity_eq_lintegral_mul _ (conditional_cont I x).measurable.ennreal_ofReal
      (m.comp (measurable_const.prodMk measurable_id))
  have p : Measurable (uncurry (conditional I)) :=
    I.c1.continuous.measurable.div ((density_cont I).measurable.comp measurable_fst)
  simp_rw [j]
  rw [joint I m,position_integral I (p.ennreal_ofReal.mul m).lintegral_prod_right]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [factorization I,ENNReal.ofReal_mul (density_nn _ _),mul_assoc]

end
end CoulombR12.SingularMoment
