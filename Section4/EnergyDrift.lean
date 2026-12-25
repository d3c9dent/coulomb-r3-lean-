import CoulombR3.Section4.EnergyFluctuation
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma ref_zero (G : Background.Solution a T) (z : PhasePoint) : refKin G.extended 0 z = ke z :=
  congrArg ke ((G.eval G.origin z).trans (G.U.initial G.origin z))

lemma along (G : Background.Solution a T) (x : State n) (ht : t ∈ Icc 0 T) :
    mean (refKin G.extended t) x - mean (refKin G.extended 0) x =
      ∫ u in Icc 0 t, mean (refPower G.extended u) x := by
  have i (j : Fin n) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun u => refPower G.extended u (x j)) (Icc 0 t) :=
    ((power_cont G _).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  unfold mean
  rw [integral_div,integral_finsetSum _ i,←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [ref_zero,kinetic_path G ht,intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]

lemma fluct_path (G : Background.Solution a T) (x : State n) (ht : t ∈ Icc 0 T) :
    fluct G.extended x t - fluct G.extended x 0 = ∫ u in Icc 0 t, slope G.extended u x := by
  let B := G.extended
  have i : ContinuousOn (fun u => mean (refPower B u) x) (Icc 0 t) :=
    (continuousOn_finsetSum _ fun j _ => (power_cont G (x j)).mono
      (Icc_subset_Icc_right ht.2)).div_const _
  have e : (∫ u in Icc 0 t, slope B u x) =
      ∫ u in Icc 0 t, mean (refPower B u) x - powerF B u :=
    setIntegral_congr_fun measurableSet_Icc fun u hu => slope_eq G ⟨hu.1,hu.2.trans ht.2⟩ x
  rw [e,integral_sub i.integrableOn_Icc
    ((powerF_cont G).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc,
    ←along G x ht,←kinetic_step G ht]
  unfold fluct
  ring

def drift (B : ExtendedBackground) (x : State n) := ∫ t in Icc 0 B.T, slope B t x ^ 2

lemma worst_le (G : Background.Solution a T) (x : State n) :
    worst G.extended x ≤ |fluct G.extended x 0| + ∫ t in Icc 0 T, |slope G.extended t x| := by
  apply sup_le G.origin.2
  intro t ht
  have h := fluct_path G x ht
  rw [sub_eq_iff_eq_add'.mp h]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_set (slope_cont G x).abs.integrableOn_Icc
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hu => Icc_subset_Icc_right ht.2 hu)

lemma worst_sq (G : Background.Solution a T) (x : State n) :
    worst G.extended x ^ 2 ≤ 2 * (fluct G.extended x 0 ^ 2 + drift G.extended x) := by
  have h := square_integral (interval_mass G.extended) (slope_cont G x).abs.integrableOn_Icc
    ((slope_cont G x).abs.pow 2).integrableOn_Icc
  simp only [sq_abs] at h
  apply (pow_le_pow_left₀ (worst_nn G x) (worst_le G x) 2).trans
  unfold drift
  change (∫ t in Icc 0 T, |slope G.extended t x|) ^ 2 ≤
    ∫ t in Icc 0 T, slope G.extended t x ^ 2 at h
  change _ ≤ 2 * (fluct G.extended x 0 ^ 2 + ∫ t in Icc 0 T, slope G.extended t x ^ 2)
  nlinarith only [h, sq_abs (fluct G.extended x 0),
    sq_nonneg (|fluct G.extended x 0| - ∫ t in Icc 0 T, |slope G.extended t x|)]

end
end CoulombR3.Section4.Energy
