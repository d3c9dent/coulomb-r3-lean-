import CoulombR3.Section4.EnergyWork
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma origin (B : ExtendedBackground) : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩

lemma law_flow (ht : t ∈ Icc 0 B.T) : MeasurePreserving (B.Φ t) (law B 0) (law B t) :=
  ⟨B.hΦ_meas t,B.hΦ_transport _ ht⟩

def duo (B : ExtendedBackground) (t : ℝ) := Prod.map (B.Φ t) (B.Φ t)

lemma twin_flow (ht : t ∈ Icc 0 B.T) : MeasurePreserving (duo B t) (twin B 0) (twin B t) := by
  have := prob (origin B)
  exact (law_flow ht).prod (law_flow ht)

lemma pair_apart (ht : t ∈ Icc 0 B.T) : ∀ᵐ q ∂twin B t, ‖q.1.1-q.2.1‖ ≠ 0 := by
  have := prob ht
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_setOfPred.mpr (by fun_prop))).mpr
  refine Eventually.of_forall fun z => ?_
  have a : (space B t) {z.1} = 0 := by
    apply le_antisymm _ bot_le
    apply (space_le ht _).trans
    simp
  rw [space,Measure.map_apply measurable_fst (measurableSet_singleton _)] at a
  rw [ae_iff]
  exact measure_mono_null (fun w h => (sub_eq_zero.mp (norm_eq_zero.mp (not_not.mp h))).symm) a

lemma over_time {g : ℝ → X → ℝ} [IsFiniteMeasure μ] (mg : Measurable (uncurry g))
    (hi : ∀ u ∈ Icc 0 t, Integrable (g u) μ)
    (b : ∀ u ∈ Icc 0 t, (∫ x, ‖g u x‖ ∂μ) ≤ C) :
    Integrable (uncurry g) ((volume.restrict (Icc 0 t)).prod μ) := by
  apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono (fun u hu => hi u hu),?_⟩
  apply Integrable.of_bound mg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact b u hu

lemma interchange {g : ℝ → X → ℝ} [IsFiniteMeasure μ] (ht : 0 ≤ t)
    (i : Integrable (uncurry g) ((volume.restrict (Icc 0 t)).prod μ)) :
    (∫ x, (∫ s in (0:ℝ)..t, g s x) ∂μ) = ∫ s in Icc 0 t, (∫ x, g s x ∂μ) := by
  rw [integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards with x
  rw [intervalIntegral.integral_of_le ht,integral_Icc_eq_integral_Ioc]

lemma loss_bound (ht : t ∈ Icc 0 B.T) :
    (∫ q, ‖loss q‖ ∂twin B t) ≤ 2*(B.C0*momentCap B 2) := by
  have := prob ht
  have i := work_int ht
  obtain ⟨h,b⟩ := moment ht (p:=2) (by norm_num) (by norm_num)
  have w : (∫ q, ‖work q‖ ∂twin B t) ≤ B.C0*momentCap B 2 := by
    apply (integral_mono_ae i.norm (h.const_mul B.C0) ?_).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left b (zero_le_one.trans B.hC0)
    have l : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0 := supports ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae l] with q hq
    exact work_bd hq
  have is : Integrable (fun q => ‖work q.swap‖) (twin B t) := i.swap.norm
  have z : (∫ q, ‖work q.swap‖ ∂twin B t) = ∫ q, ‖work q‖ ∂twin B t :=
    integral_prod_swap (fun q => ‖work q‖)
  apply (integral_mono (loss_int ht).norm (i.norm.add is) ?_).trans
  · rw [integral_add' i.norm is,z,two_mul]
    exact add_le_add w w
  intro q
  simp only [loss_eq,norm_neg]
  exact norm_add_le _ _

end
end CoulombR3.Section4.Energy
