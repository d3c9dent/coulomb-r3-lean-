import CoulombR12.WindowDetails.Bounds

/-! The full intermediate Jacobian bound with the inner integral, boundary term and exterior derivative, and both strict improvements. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section4.InitialWindow (rho outsideBall surface_mass unit_norm)
open CoulombR3.Section2.Particles CoulombR3.Section2.Background Picard
open CoulombR12.Window
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
variable {n : ℕ} {T t r ε : ℝ} {I : Datum} {P : Density T}

theorem jacobian (ht : t ∈ Icc 0 T) (h : P.f 0 = I.p) (v : Trial I P t) :
    P.D₀ t ≤ 4*Real.pi*derivativeHeight P t + 4*Real.pi*densityHeight P t + 2 ∧
      4*Real.pi*derivativeHeight P t + 4*Real.pi*densityHeight P t + 2 ≤ slope I := by
  obtain ⟨a₀,a,b₀,b⟩ := caps ht h v
  constructor
  · apply ciSup_le
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have n : ‖∫ y in Metric.ball 0 1, dconv P t x u y‖ ≤
        derivativeHeight P t * ‖u‖ * (4*Real.pi) := by
      apply inner_estimate
      intro y
      rw [dconv,norm_smul]
      exact mul_le_mul_of_nonneg_right (((fderiv ℝ (rho (P.f t)) (x-y)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (pointwise ht h v _).2 (norm_nonneg _))) (norm_nonneg _)
    have m : ‖Window.boundary P t x u‖ ≤ ‖u‖ * densityHeight P t * (4*Real.pi) := by
      rw [← surface_mass]
      apply norm_integral_le_of_norm_le_const
      refine Eventually.of_forall ?_
      intro θ
      rw [norm_smul,Real.norm_eq_abs,conv,norm_smul,norm_coulombK,unit_norm,one_pow,inv_one,mul_one]
      exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by rw [unit_norm,one_mul]))
        (pointwise ht h v _).1 (norm_nonneg _) (norm_nonneg _)
    rw [three_terms P ht x u]
    refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
      (add_le_add n m)) (far_bound P ht x u)).trans_eq ?_)
    ring
  have pos := (by positivity : 0 ≤ 4*Real.pi)
  unfold Window.slope
  linarith only [mul_le_mul_of_nonneg_left a pos,mul_le_mul_of_nonneg_left b pos]

theorem strict (ht : t ≤ T₀ I) :
    (speed I+force I*t ≤ speed I+1/2 ∧ speed I+1/2 < speed I+1) ∧
      (grad I * Real.exp ((1+slope I)*t) ≤ Real.sqrt 2*grad I ∧
        Real.sqrt 2*grad I < 2*grad I) :=
  ⟨⟨add_le_add le_rfl (inc ht),by linarith⟩,improve ht,strict_grad I⟩

end
end CoulombR12.WindowDetails
