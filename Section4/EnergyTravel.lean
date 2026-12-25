import CoulombR3.Section4.EnergyInitial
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


lemma motion_eq (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : 0 ≤ t) (i : Fin n) :
    (run x t i).1 - (x i).1 = ∫ u in Icc 0 t, (run x u i).2 := by
  have int := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) ht
    ((run_spec np hx).2.2.1.mono Icc_subset_Ici_self)
  let v : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj i
  let L := (ContinuousLinearMap.fst ℝ R3 R3).comp v
  have e := congrArg L (equation np hx ht)
  rw [←L.intervalIntegral_comp_comm int,intervalIntegral.integral_of_le ht,
    ←integral_Icc_eq_integral_Ioc] at e
  exact e

lemma motion_cont (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (t : ℝ) (i : Fin n) :
    ContinuousOn (fun r => (run x r i).2) (Icc 0 t) :=
  (continuousOn_pi.mp ((run_spec np hx).2.1.mono Icc_subset_Ici_self) i).snd

lemma across (B : ExtendedBackground) {f : ℝ → R3}
    (c : ContinuousOn f (Icc 0 B.T)) (ht : t ∈ Icc 0 B.T) :
    ‖∫ r in Icc 0 t, f r‖^2 ≤ ∫ r in Icc 0 B.T, ‖f r‖^2 := by
  have b := setIntegral_mono_set (μ:=volume) c.norm.integrableOn_Icc
    (Eventually.of_forall fun _ => norm_nonneg _)
    (s:=Icc 0 t) (Eventually.of_forall fun _ hu => Icc_subset_Icc_right ht.2 hu)
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans b) 2).trans
    (square_integral (interval_mass B) c.norm.integrableOn_Icc (c.norm.pow 2).integrableOn_Icc)

lemma travel (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : t ∈ Icc 0 B.T)
    (i : Fin n) (h : ‖x i‖ ≤ R) :
    ‖(run x t i).1‖^2 ≤ 2*R^2 + 4 * ∫ r in Icc 0 B.T, ke (run x r i) := by
  have e := (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add
    (run x t i).1 (x i).1) 2)
  rw [motion_eq np hx ht.1] at e
  have u := across B (motion_cont np hx B.T i) ht
  have v := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans h) 2
  unfold ke
  rw [integral_const_mul]
  nlinarith only [e,u,v,sq_nonneg (‖∫ r in Icc 0 t, (run x r i).2‖-‖(x i).1‖)]

end
end CoulombR3.Section4.Energy
