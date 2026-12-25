import CoulombR3.Section4.EnergyKinetic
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


lemma power_expected (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    (∫ z, refPower G.extended t z ∂law G.extended 0) = powerF G.extended t := by
  have e : Measurable (uncurry G.extended.E) := G.field.measurable_value
  have m : Measurable (fieldPower G.extended t) :=
    measurable_snd.inner (e.comp (measurable_const.prodMk measurable_fst))
  exact moved (law_flow (B:=G.extended) ht) m

lemma kin_expected (ht : t ∈ Icc 0 B.T) :
    (∫ z, refKin B t z ∂law B 0) = kinF B t := moved (law_flow ht) ke_m

lemma kinetic_step (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    kinF G.extended t - kinF G.extended 0 = ∫ u in Icc 0 t, powerF G.extended u := by
  let B := G.extended
  have := prob (origin B)
  rw [←kin_expected (B:=B) ht]
  change (∫ z, refKin B t z ∂law B 0) - (∫ z, ke z ∂law B 0) = _
  rw [←integral_sub (ref_int (B:=B) ht) (kin_law (origin B))]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall (kinetic_path G ht)))
    (Eq.trans (interchange ht.1 (power_int G ht)) ?_)
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu =>
    power_expected G ⟨hu.1,hu.2.trans ht.2⟩

theorem conservation (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    kinF G.extended t + potF G.extended t = kinF G.extended 0 + potF G.extended 0 := by
  linarith [kinetic_step G ht,potential_step G ht]

lemma kinF_nn (B : ExtendedBackground) (t : ℝ) : 0 ≤ kinF B t :=
  integral_nonneg ke_nn

lemma potF_nn (B : ExtendedBackground) (t : ℝ) : 0 ≤ potF B t :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => pe_nn ..)

lemma kinF_cont (G : Background.Solution a T) :
    ContinuousOn (kinF G.extended) (Icc 0 T) := by
  let B := G.extended
  have := prob (origin B)
  have h := (power_int G (right_mem_Icc.mpr G.origin.2)).integral_prod_left
  let f (t : ℝ) := ∫ z, refPower B t z ∂law B 0
  have i : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.origin.2).mpr h
  have c := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le G.origin.2] at c
  apply (c.add (continuousOn_const (c:=kinF B 0))).congr
  intro t ht
  change kinF G.extended t = (∫ u in (0:ℝ)..t, f u) + kinF G.extended 0
  apply sub_eq_iff_eq_add.mp
  rw [kinetic_step G ht,intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ hu =>
    (power_expected G ⟨hu.1,hu.2.trans ht.2⟩).symm

lemma potF_cont (G : Background.Solution a T) :
    ContinuousOn (potF G.extended) (Icc 0 T) := by
  let B := G.extended
  apply ((continuousOn_const (c:=kinF B 0 + potF B 0)).sub (kinF_cont G)).congr
  exact fun _ ht => eq_sub_of_add_eq' (conservation G ht)

end
end CoulombR3.Section4.Energy
