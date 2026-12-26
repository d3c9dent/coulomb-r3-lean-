import CoulombR3.Section4.InitialWindowBoundary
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


lemma kernel_C {x : R3} (h : x ≠ 0) : ContDiffAt ℝ 1 coulombK x := by
  have i : ContDiffAt ℝ 1 (fun x : R3 => x) x := contDiffAt_id
  exact (((i.norm ℝ h).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul i

lemma kernel_derivative {x : R3} (h : x ≠ 0) (u : R3) :
    fderiv ℝ coulombK x u =
      (‖x‖^3)⁻¹ • (u - (3*⟪x,u⟫ / ‖x‖^2) • x) := by
  have hp := norm_ne_zero_iff.mpr h
  have p := (hasDerivAt_inv (pow_ne_zero 3 hp)).comp_hasFDerivAt x ((radius_deriv h).pow 3)
  have a := p.fun_smul (hasFDerivAt_id (𝕜:=ℝ) x)
  have e := a.fderiv
  change fderiv ℝ coulombK x = _ at e
  rw [e]
  change (‖x‖^3)⁻¹ • u + (-((‖x‖^3)^2)⁻¹ * ((3 • ‖x‖^(3-1:ℕ)) *
    (‖x‖⁻¹ * ⟪x,u⟫))) • x = _
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  rw [nsmul_eq_mul]
  norm_num
  field_simp

lemma reflection_cap {x : R3} (h : x ≠ 0) (u : R3) :
    ‖u - (3*⟪x,u⟫ / ‖x‖^2) • x‖ ≤ 2*‖u‖ := by
  have hp := norm_pos_iff.mpr h
  have a : ⟪x,u⟫^2 ≤ ‖x‖^2*‖u‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x u,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  nlinarith

lemma kernel_cap {x : R3} (h : 1 ≤ ‖x‖) : ‖fderiv ℝ coulombK x‖ ≤ 2 := by
  have e := norm_pos_iff.mp (zero_lt_one.trans_le h)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [kernel_derivative e,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (one_le_pow₀ h))).trans (reflection_cap e u)

end
end CoulombR3.Section4.InitialWindow
