import CoulombR3.Section4.InitialWindowDensity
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


lemma rho_derivative (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (rho (P.f t)) (∫ v : R3, spatialD P t x v) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x v : R3 => P.f t (x,v)) (F':=spatialD P t) univ_mem
    (Eventually.of_forall fun y => (velocity_int P ht y).1) (velocity_int P ht x)
    (spatial_int P ht x).1 (Eventually.of_forall fun v y _ => spatial_le P ht y v)
    (slab_int P) (Eventually.of_forall fun v y _ => ?_)
  have a : HasFDerivAt (fun x : R3 => (x,v)) incX y :=
    (hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const _ _)
  exact (P.phaseDeriv t ht _).comp y a

lemma rho_c1 (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (rho (P.f t)) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (rho_derivative P ht x).differentiableAt,?_⟩
  rw [show fderiv ℝ (rho (P.f t)) = fun x => ∫ v, spatialD P t x v from
    funext fun x => (rho_derivative P ht x).fderiv]
  refine continuous_of_dominated (fun x => (spatial_int P ht x).1)
    (fun x => Eventually.of_forall fun v => spatial_le P ht x v) (slab_int P) ?_
  exact Eventually.of_forall fun v =>
    (spatial_cont P ht).comp (continuous_id.prodMk continuous_const)

lemma drho (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
    fderiv ℝ (rho (P.f t)) x u = ∫ v, P.phaseD t (x,v) (u,0) := by
  rw [(rho_derivative P ht x).fderiv,ContinuousLinearMap.integral_apply (spatial_int P ht x)]
  rfl

lemma rho_shift (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    HasCompactSupport (fun y => rho (P.f t) (x-y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x P.c₀) ?_
  intro y hy
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact rho_supp P ht hy

end
end CoulombR3.Section4.InitialWindow
