import CoulombR3.Section4.InitialWindowClassical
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


open Picard.Box

lemma along (P : ClassicalDensity T) (hs : s ∈ Icc 0 T) (z : PhasePoint)
    (ht : t ∈ Icc 0 T) : P.f t ((trajectories P hs).atPhase z t) = P.f s z := by
  have h := mild P
  have e := (trajectories P hs).restart (h.toBox.flow hs) hs hs
    (kp P.c₀ P.cf).le h.toBox.vi h.toBox.vlip z ht
  rw [(trajectories P hs).initial hs] at e
  rw [← e]
  exact h.along hs z t ht

lemma from_initial (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (h : P.f 0 = I.p) (z : PhasePoint) :
    P.f t z = I.p ((trajectories P ht).atPhase z 0) := by
  rw [← h]
  exact (along P ht z (show 0 ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩)).symm

lemma uniform (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (h : P.f 0 = I.p) (z : PhasePoint) : P.f t z ≤ height I := by
  rw [from_initial P ht h]
  exact height_bound _ _

lemma mass_one (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) :
    (∫ z, P.f t z) = 1 := by
  have o : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hp := preserves P o ht
  have e := hp.lintegral_comp (P.jet.slice ht).measurable.ennreal_ofReal
  have := P.prob
  have h : (∫⁻ z, ENNReal.ofReal (P.f 0 z)) = 1 := by
    simpa only [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      using (measure_univ (μ:=phaseDensity (P.f 0)))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (P.nonneg t ht))
    (P.jet.slice ht).aestronglyMeasurable,← e]
  simp_rw [along P o _ ht,h,ENNReal.toReal_one]

lemma density_int (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) : Integrable (P.f t) :=
  Integrable.of_integral_ne_zero (by rw [mass_one P ht]; norm_num)

lemma flow_joint (P : ClassicalDensity T) (hs : s ∈ Icc 0 T) :
    Continuous (fun p : Icc 0 T × PhasePoint =>
      (trajectories P hs).atPhase p.2 p.1) := by
  have h := (canonical P).continuous_transport (a:=0) (b:=T)
    (g:=fun _ => 0) integrableOn_zero
  let ι (p : Icc 0 T × PhasePoint) : Icc 0 T × PhasePoint × Icc 0 T :=
    (⟨s,hs⟩,p.2,p.1)
  have c : Continuous ι := continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  simpa only [Function.comp_def,ι,RoughSpatialField.transport,trajectories] using h.comp c

end
end CoulombR3.Section4.InitialWindow
