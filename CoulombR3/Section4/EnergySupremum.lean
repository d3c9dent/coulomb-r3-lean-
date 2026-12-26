import CoulombR3.Section4.EnergyUStatistic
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


lemma sup_meas [TopologicalSpace X] [OpensMeasurableSpace X] {F : X → ℝ → ℝ}
    (hc : ∀ t ∈ Icc 0 T, Continuous (fun x => F x t))
    (hb : ∀ x, BddAbove (F x '' Icc 0 T)) : Measurable (fun x => bulkSupOn (F x) T) := by
  simp only [bulkSupOn,image_eq_range] at hb ⊢
  exact (lowerSemicontinuous_ciSup (f:=fun t : Icc 0 T => fun x => F x t.val)
    hb fun t => (hc t t.property).lowerSemicontinuous).measurable

lemma sup_le {F : ℝ → ℝ} (ht : 0 ≤ T) (h : ∀ t ∈ Icc 0 T, F t ≤ C) :
    bulkSupOn F T ≤ C := by
  apply csSup_le ((nonempty_Icc.mpr ht).image _)
  rintro _ ⟨t,m,rfl⟩
  exact h t m

lemma at_le_sup {F : ℝ → ℝ} (h : ContinuousOn F (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    F t ≤ bulkSupOn F T := le_csSup (isCompact_Icc.bddAbove_image h) ⟨t,ht,rfl⟩

lemma int_const_le [IsFiniteMeasure μ] (h : μ.real univ ≤ 1) (hc : 0 ≤ C) :
    (∫ _ : X, C ∂μ) ≤ C := by
  rw [integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left hc h

lemma square_integral {g : X → ℝ} [IsFiniteMeasure μ] (h : μ.real univ ≤ 1) (i : Integrable g μ)
    (j : Integrable (fun x => g x^2) μ) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let m := ∫ x, g x ∂μ
  have w : (∫ x, 2*m*g x ∂μ) ≤ ∫ x, g x ^ 2 + m ^ 2 ∂μ :=
    integral_mono (i.const_mul _) (j.add (integrable_const _)) (fun x => by
      dsimp only;nlinarith [sq_nonneg (g x-m)])
  rw [integral_const_mul,integral_add j (integrable_const _)] at w
  change 2*m*m ≤ _ at w
  change m^2 ≤ _
  linarith [int_const_le h (sq_nonneg m)]

lemma interval_mass (B : ExtendedBackground) :
    (volume.restrict (Icc 0 B.T)).real univ ≤ 1 := by
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Icc,sub_zero]
  exact max_le B.hT_le_one zero_le_one

end
end CoulombR3.Section4.Energy
