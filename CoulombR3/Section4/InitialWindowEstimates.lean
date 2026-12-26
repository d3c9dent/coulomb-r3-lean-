import CoulombR3.Section4.InitialWindowIdentity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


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

lemma far_bound (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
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
end CoulombR3.Section4.InitialWindow
