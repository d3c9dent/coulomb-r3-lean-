import CoulombR3.Section4.WarmDisintegration
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def center (I : Initial) (x : R3) : R3 :=
  ∫ v, conditional I x v • v

lemma center_eq (I : Initial) (x : R3) :
    center I x = ∫ v, v ∂fiber I x := by
  rw [fiber,integral_withDensity_eq_integral_toReal_smul
    (conditional_cont I x).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (conditional_nn I x _)]
  rfl

lemma center_meas (I : Initial) : Measurable (center I) := by
  have m : Measurable (uncurry (conditional I)) :=
    I.smooth.continuous.measurable.div ((density_cont I).measurable.comp measurable_fst)
  have g : StronglyMeasurable (uncurry (fun x v => conditional I x v • v)) :=
    (m.smul measurable_snd).stronglyMeasurable
  exact g.integral_prod_right.measurable

lemma weighted_int (I : Initial) (x : R3) : Integrable (fun v : R3 => I.p (x,v) • v) :=
  ((slice_cont I x).smul continuous_id).integrable_of_hasCompactSupport
    ((slice_compact I x).smul_right (f':=id))

lemma center_weighted (I : Initial) (x : R3) :
    rho I.p x • center I x = ∫ v : R3, I.p (x,v) • v := by
  rw [center,← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by dsimp only; rw [smul_smul,← factorization]

lemma center_sub_int (I : Initial) (x : R3) :
    Integrable (fun v : R3 => I.p (x,v) • (v - center I x)) := by
  simp_rw [smul_sub]
  exact (weighted_int I x).sub ((slice_int I x).smul_const _)

lemma centered (I : Initial) (x : R3) :
    (∫ v : R3, I.p (x,v) • (v - center I x)) = 0 := by
  simp_rw [smul_sub]
  rw [integral_sub (weighted_int I x) ((slice_int I x).smul_const _),integral_smul_const,
    ← center_weighted]
  exact sub_self _

lemma center_bound (I : Initial) (x : R3) : ‖center I x‖ ≤ speed I := by
  by_cases h : 0 < rho I.p x
  · apply le_of_mul_le_mul_left _ h
    rw [← Real.norm_of_nonneg h.le,← norm_smul,center_weighted,Real.norm_of_nonneg h.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [rho,← integral_mul_const]
    apply integral_mono (weighted_int I x).norm ((slice_int I x).mul_const (speed I))
    intro v
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (I.nn _)]
    by_cases hz : I.p (x,v) = 0
    · rw [hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (show ‖v‖ ≤ speed I from speed_bound (I:=I) (z:=(x,v)) hz) (I.nn (x,v))
  · have q := le_antisymm (not_lt.mp h) (density_nn I x)
    simpa [center,conditional,q] using speed_nn I

end
end CoulombR3.Section4.Warm
