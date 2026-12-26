import CoulombR3.Section4.EnergyConservation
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


lemma power_cont (G : Background.Solution a T) (z : PhasePoint) :
    ContinuousOn (fun t => refPower G.extended t z) (Icc 0 T) :=
  ((G.tangent z).fst.inner (G.tangent z).snd).congr fun _ h =>
    congrArg (inner ℝ _) (G.e_eq h _)

lemma powerF_cont (G : Background.Solution a T) :
    ContinuousOn (powerF G.extended) (Icc 0 T) := by
  let B := G.extended
  have := prob (origin B)
  have c : ContinuousOn (fun t => ∫ z, refPower B t z ∂law B 0) (Icc 0 T) := by
    apply continuousOn_of_dominated (F:=refPower B)
      (fun _ ht => (power_fibre G ht).aestronglyMeasurable) _
      (integrable_const (B.C0*B.Emax)) (Eventually.of_forall (power_cont G))
    exact fun u hu => (flow_ae (B:=B) hu).mono fun _ h =>
      (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h u)
  exact c.congr fun _ ht => (power_expected G ht).symm

lemma derivatives (G : Background.Solution a T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (kinF G.extended) (powerF G.extended t) t ∧
    HasDerivAt (potF G.extended) (-powerF G.extended t) t := by
  have m : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hi := (powerF_cont G).integrableOn_Icc (μ:=volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable m
  have d := intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc G.origin (Ioo_subset_Icc_self ht))).intervalIntegrable
    hm ((powerF_cont G).continuousAt m)
  constructor
  · apply (d.add_const (kinF G.extended 0)).congr_of_eventuallyEq
    filter_upwards [m] with u hu
    rw [intervalIntegral.integral_of_le hu.1,←integral_Icc_eq_integral_Ioc]
    exact sub_eq_iff_eq_add.mp (kinetic_step G hu)
  apply (d.neg.add_const (potF G.extended 0)).congr_of_eventuallyEq
  filter_upwards [m] with u hu
  simp only [Pi.neg_apply,intervalIntegral.integral_of_le hu.1,←integral_Icc_eq_integral_Ioc]
  exact sub_eq_iff_eq_add.mp (potential_step G hu)

end
end CoulombR3.Section4.Energy
