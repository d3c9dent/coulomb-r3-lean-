import CoulombR3.Section4.DilutionLaw
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Dilution
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow CoulombR3.Section4.Units
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I J : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ} {α β : ℝ}


lemma dilute_height (I : Initial) (hp : 0 < R) :
    height (dilute I R) = (R^3)⁻¹ * height I := by
  rw [dilute_eq I hp,height_change]
  simp [jac]

lemma dilute_grad (I : Initial) (h : 1 ≤ R) :
    grad (dilute I R) ≤ (R^3)⁻¹ * grad I := by
  have hp := zero_lt_one.trans_le h
  rw [dilute_eq I hp]
  simpa only [jac,one_pow,inv_one,mul_one,max_eq_right (inv_le_one_of_one_le₀ h)] using
    grad_change I hp zero_lt_one

lemma speed_cap (I : Initial) (bp : 0 < b) (R : ℝ) :
    speed (transformed I bp R) ≤ b * speed I := by
  refine (speed_change _ _ _).trans (mul_le_mul_of_nonneg_left ?_ bp.le)
  by_cases h : 0 < R
  · rw [dilute_eq I h]
    simpa using speed_change I h zero_lt_one
  · simp [dilute,h]

lemma height_formula (I : Initial) (bp : 0 < b) (hp : 0 < R) :
    height (transformed I bp R) = b^3 * ((R^3)⁻¹ * height I) := by
  rw [transformed,height_change,clock_jac bp,dilute_height I hp]

lemma grad_cap (I : Initial) (bp : 0 < b) (h : 1 ≤ R) :
    grad (transformed I bp R) ≤ b^3 * ((R^3)⁻¹ * grad I) * max (b^2) b⁻¹ := by
  refine (grad_change _ _ _).trans ?_
  rw [clock_jac bp,inv_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dilute_grad I h) (by positivity)) (by positivity)

lemma vanishing (C : ℝ) :
    Tendsto (fun R : ℝ => (R^3)⁻¹ * C) atTop (𝓝 0) := by
  have m := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α:=ℝ) (n:=3) (by decide))
  simpa only [comp_def, zero_mul] using m.mul_const C

lemma small_height (I : Initial) (bp : 0 < b) :
    Tendsto (fun R : ℝ => height (transformed I bp R)) atTop (𝓝 0) := by
  have m := (vanishing (height I)).const_mul (b^3)
  rw [mul_zero] at m
  exact m.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (height_formula I bp h).symm)

lemma small_grad (I : Initial) (bp : 0 < b) :
    Tendsto (fun R : ℝ => grad (transformed I bp R)) atTop (𝓝 0) := by
  have m := ((vanishing (grad I)).const_mul (b^3)).mul_const (max (b^2) b⁻¹)
  rw [mul_zero,zero_mul] at m
  exact squeeze_zero' (Eventually.of_forall fun _ => (grad_pos _).le)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ h => grad_cap I bp h) m

end
end CoulombR3.Section4.Dilution
