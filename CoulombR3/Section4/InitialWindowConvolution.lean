import CoulombR3.Section4.InitialWindowBounds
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


set_option synthInstance.maxSize 8192

def conv (P : ClassicalDensity T) (t : ℝ) (x y : R3) :=
  rho (P.f t) (x-y) • coulombK y

def dconv (P : ClassicalDensity T) (t : ℝ) (x u y : R3) :=
  fderiv ℝ (rho (P.f t)) (x-y) u • coulombK y

lemma spatial_field (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (conv P t x) ∧ selfField P.f t x = ∫ y, conv P t x y := by
  let h := term scalarK P.f t x
  have i : Integrable h (volume.prod volume) := P.jet.int scalarK ht x
  have e : conv P t x = fun y : R3 => ∫ v : R3, h (y,v) := by
    funext y
    change (∫ v, P.f t (x-y,v)) • coulombK y = ∫ v, P.f t (x-y,v) • coulombK y
    rw [integral_smul_const]
  rw [e,selfField_eq]
  exact ⟨i.integral_prod_left,integral_prod h i⟩

lemma spatial_jacobian (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
    Integrable (dconv P t x u) ∧ P.J t x u = ∫ y, dconv P t x u y := by
  let h := term (liftK scalarK) P.phaseD t x
  have i : Integrable h (volume.prod volume) := P.jetD.int _ ht x
  have e : dconv P t x u = fun y : R3 => ∫ v : R3, h (y,v) u := by
    funext y
    rw [dconv,drho P ht]
    rw [← integral_smul_const]
    rfl
  rw [e]
  have j := i.apply_continuousLinearMap u
  refine ⟨j.integral_prod_left,?_⟩
  change (∫ z, h z ∂volume.prod volume) u = _
  rw [ContinuousLinearMap.integral_apply i,integral_prod _ j]

end
end CoulombR3.Section4.InitialWindow
