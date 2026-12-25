import CoulombR3.Section4.InitialWindowBounds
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


lemma rho_mass (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    (∫ x, rho (P.f t) x) = 1 := by
  have u : Integrable (P.f t) (volume.prod volume) := density_int P ht
  exact (integral_prod (P.f t) u).symm.trans (mass_one P ht)

lemma rho_integrable (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    Integrable (rho (P.f t)) :=
  Integrable.of_integral_ne_zero (by rw [rho_mass P ht]; norm_num)

lemma rho_shift_int (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun y => rho (P.f t) (x-y)) :=
  ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding).mpr (rho_integrable P ht)

lemma rho_shift_mass (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    (∫ y, rho (P.f t) (x-y)) = 1 := by
  rw [(Measure.measurePreserving_sub_left volume x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (rho (P.f t)),rho_mass P ht]

lemma split_integral {f : R3 → R3} (i : Integrable f) :
    (∫ y, f y) = (∫ y in Metric.ball 0 1, f y) + ∫ y in outsideBall, f y := by
  have h : (Metric.ball (0:R3) 1)ᶜ =ᵐ[volume] outsideBall := by
    have e : ∀ᵐ y : R3, y ∉ sphere 0 1 := by
      simp only [ae_iff,not_not,Set.ofPred_mem_eq,Measure.addHaar_sphere]
    filter_upwards [e] with y hy
    simp only [mem_sphere_zero_iff_norm] at hy
    simp only [mem_compl_iff,mem_ball_zero_iff,not_lt,outsideBall,mem_ofPred_eq]
    exact ⟨fun a => lt_of_le_of_ne a (fun q => hy q.symm), fun a => a.le⟩
  rw [← setIntegral_congr_set h]
  exact (integral_add_compl measurableSet_ball i).symm

lemma inner_estimate {f : R3 → R3} (dom : ∀ y, ‖f y‖ ≤ C*‖coulombK y‖) :
    ‖∫ y in Metric.ball 0 1, f y‖ ≤ C*(4*Real.pi) := by
  have j : IntegrableOn (fun y => ‖coulombK y‖) (Metric.ball (0:R3) 1) :=
    Integrable.of_integral_ne_zero (by rw [polar_unit]; positivity)
  refine (norm_integral_le_of_norm_le (j.const_mul C) (Eventually.of_forall dom)).trans_eq ?_
  rw [integral_const_mul,polar_unit]

lemma outer_estimate {f : R3 → R3} (ht : t ∈ Icc 0 T) (cp : 0 ≤ C) (x : R3)
    (dom : ∀ y ∈ outsideBall, ‖f y‖ ≤ C*rho (P.f t) (x-y)) :
    ‖∫ y in outsideBall, f y‖ ≤ C := by
  have j := (rho_shift_int P ht x).const_mul C
  have nn : ∀ y, 0 ≤ C*rho (P.f t) (x-y) := fun y => mul_nonneg cp (rho_nn P ht _)
  refine (norm_integral_le_of_norm_le j.integrableOn
    ((ae_restrict_iff' exterior_m).mpr (Eventually.of_forall dom))).trans ?_
  refine (setIntegral_le_integral j (Eventually.of_forall nn)).trans_eq ?_
  rw [integral_const_mul,rho_shift_mass P ht x,mul_one]

end
end CoulombR3.Section4.InitialWindow
