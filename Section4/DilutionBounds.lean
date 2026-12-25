import CoulombR3.Section4.UnitsArbitrary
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


lemma height_change (I : Initial) (hp : 0 < α) (hq : 0 < β) :
    height (changeInitial I hp hq) = jac α β * height I := by
  have jp := jac_pos hp hq
  refine le_antisymm (ciSup_le fun z =>
    mul_le_mul_of_nonneg_left (height_bound I (diag α⁻¹ β⁻¹ z)) jp.le) ?_
  rw [← le_div_iff₀' jp]
  refine ciSup_le fun z => (le_div_iff₀' jp).mpr ?_
  have p := height_bound (changeInitial I hp hq) (diag α β z)
  change jac α β * I.p (diag α⁻¹ β⁻¹ (diag α β z)) ≤ _ at p
  rwa [diag_back hp hq] at p

lemma speed_change (I : Initial) (hp : 0 < α) (hq : 0 < β) :
    speed (changeInitial I hp hq) ≤ β * speed I := by
  obtain ⟨z,hz,e,_⟩ := speed_max (changeInitial I hp hq)
  rw [← e]
  have a : tsupport (changeInitial I hp hq).p ⊆ {w : PhasePoint | ‖w.2‖ ≤ β * speed I} := by
    refine closure_minimal ?_ (isClosed_le continuous_snd.norm continuous_const)
    intro w hw
    have u : I.p (diag α⁻¹ β⁻¹ w) ≠ 0 := by
      intro b
      exact hw (show jac α β * I.p (diag α⁻¹ β⁻¹ w) = 0 by rw [b,mul_zero])
    have v := speed_bound u
    rw [dv,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hq).le,inv_mul_eq_div] at v
    exact (div_le_iff₀' hq).mp v
  exact a hz

lemma l2_change (hp : 0 ≤ α) (hq : 0 ≤ β) (z : PhasePoint) :
    ‖lift (diag α β z)‖ ≤ max α β * ‖lift z‖ := by
  have a : 0 ≤ max α β := hp.trans (le_max_left ..)
  apply le_of_sq_le_sq _ (by positivity)
  rw [euclidean,mul_pow,euclidean,dx,dv,norm_smul,norm_smul,Real.norm_of_nonneg hp,
    Real.norm_of_nonneg hq,mul_pow,mul_pow,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (le_max_left ..) _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq (le_max_right ..) _) (sq_nonneg _))

lemma grad_change (I : Initial) (hp : 0 < α) (hq : 0 < β) :
    grad (changeInitial I hp hq) ≤ jac α β * grad I * max α⁻¹ β⁻¹ := by
  let J := changeInitial I hp hq
  have jp := jac_pos hp hq
  have gp := grad_pos I
  apply ciSup_le
  intro z
  apply grad_of_slope (J.smooth.differentiable (by simp) z).hasFDerivAt (by positivity)
  intro u v
  change ‖jac α β*I.p (diag α⁻¹ β⁻¹ u) - jac α β*I.p (diag α⁻¹ β⁻¹ v)‖ ≤ _
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg jp.le]
  refine (mul_le_mul_of_nonneg_left (initial_slope I _ _) jp.le).trans ?_
  rw [← map_sub,← mul_assoc,mul_assoc (jac α β * grad I)]
  exact mul_le_mul_of_nonneg_left (l2_change (by positivity) (by positivity) _)
    (mul_nonneg jp.le gp.le)

end
end CoulombR3.Section4.Dilution
