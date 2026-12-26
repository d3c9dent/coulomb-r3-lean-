import CoulombR3.Section4.InitialWindowConvolution
import CoulombR3.Section4.InitialWindowKernel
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


def far (P : ClassicalDensity T) (t : ℝ) (x u y : R3) :=
  rho (P.f t) (x-y) • fderiv ℝ coulombK y u

lemma conv_c (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3)
    {y : R3} (ne : y ≠ 0) : ContDiffAt ℝ 1 (conv P t x) y :=
  ((rho_c1 P ht).contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id)).smul (kernel_C ne)

lemma conv_diff (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3)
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

lemma conv_supp (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasCompactSupport (conv P t x) :=
  (rho_shift P ht x).smul_right

lemma far_integrable (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
    IntegrableOn (far P t x u) outsideBall := by
  have c : ∀ y ≠ 0, ContinuousAt (far P t x u) y := by
    intro y ne
    have e : Continuous (fun w => rho (P.f t) (x-w)) :=
      (rho_c1 P ht).continuous.comp (continuous_const.sub continuous_id)
    exact e.continuousAt.smul
      (((kernel_C ne).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  exact outside_int c (rho_shift P ht x).smul_right

end
end CoulombR3.Section4.InitialWindow
