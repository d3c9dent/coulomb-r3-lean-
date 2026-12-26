import CoulombR3.Section4.InitialWindowSplit
import CoulombR3.Section4.InitialWindowExteriorK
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


def boundary (P : ClassicalDensity T) (t : ℝ) (x u : R3) :=
  ∫ θ : Sphere₂, ⟪(θ:R3),u⟫ • conv P t x θ ∂surface

lemma boundary_term (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
    (∫ y in outsideBall, dconv P t x u y) =
      boundary P t x u + ∫ y in outsideBall, far P t x u y := by
  have j := exterior_parts (f:=conv P t x)
    (fun _ h => (conv_c P ht _ h).differentiableAt one_ne_zero)
    (fun _ h => (conv_c P ht _ h).continuousAt_fderiv one_ne_zero)
    (conv_supp P ht x) u
  have e : EqOn (fun y => fderiv ℝ (conv P t x) y u)
      (fun y => far P t x u y - dconv P t x u y) outsideBall :=
    fun _ h => conv_diff P ht x u (norm_pos_iff.mp (zero_lt_one.trans h))
  rw [setIntegral_congr_fun exterior_m e,integral_sub (far_integrable P ht x u)
    (spatial_jacobian P ht x u).1.integrableOn] at j
  change _ - _ = -boundary P t x u at j
  have q := congrArg Neg.neg j
  rw [neg_sub,neg_neg] at q
  exact sub_eq_iff_eq_add.mp q

/-- The three-term formula in the proof of (l:window), applied to any
direction u. Here K is the actual Coulomb kernel on R³. -/
theorem three_terms (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x u : R3) :
    fderiv ℝ (selfField P.f t) x u =
      (∫ y in Metric.ball (0:R3) 1, fderiv ℝ (rho (P.f t)) (x-y) u • coulombK y) +
      (∫ θ : Sphere₂, ⟪(θ:R3),u⟫ • (rho (P.f t) (x-θ) • coulombK θ) ∂surface) +
      (∫ y in outsideBall, rho (P.f t) (x-y) • fderiv ℝ coulombK y u) := by
  obtain ⟨i,e⟩ := spatial_jacobian P ht x u
  rw [(P.de _ ht _).fderiv,e,split_integral i,boundary_term P ht x u,← add_assoc]
  rfl

end
end CoulombR3.Section4.InitialWindow
