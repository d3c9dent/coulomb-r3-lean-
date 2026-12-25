import CoulombR3.Section4.AveragesExpected
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma l2_bounded (m : Measurable g) (h : ∀ x, |g x| ≤ C) : MemLp g 2 μ :=
  MemLp.of_bound m.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact h x)

lemma tensor {f : X × Y → ℝ} (mf : Measurable f) (b : ∀ z, |f z| ≤ C)
    (a : ∀ x, variance (fun y => f (x,y)) ν ≤ L)
    (w : ∀ x x' y, f (x,y) - f (x',y) ≤ d) :
    variance f (μ.prod ν) ≤ L + d^2 := by
  let g (x : X) := ∫ y, f (x,y) ∂ν
  have mg : Measurable g := mf.stronglyMeasurable.integral_prod_right'.measurable
  have hi := l2_bounded (μ:=μ.prod ν) mf b
  have hy (x : X) : MemLp (fun y => f (x,y)) 2 ν :=
    l2_bounded (mf.comp measurable_prodMk_left) (fun _ => b _)
  have hg : MemLp g 2 μ := by
    apply l2_bounded mg (C:=C)
    intro x
    unfold g
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have e := integral_mono (((hy x).integrable (by norm_num)).norm)
      (integrable_const C) (fun y => (Real.norm_eq_abs _).le.trans (b _))
    simpa using e
  have diff (x x' : X) : g x - g x' ≤ d := by
    unfold g
    rw [← integral_sub ((hy x).integrable (by norm_num)) ((hy x').integrable (by norm_num))]
    have e := integral_mono (((hy x).integrable (by norm_num)).sub
      ((hy x').integrable (by norm_num))) (integrable_const d) (w x x')
    simpa using e
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have v : variance g μ ≤ d^2 := by
    have p : ∀ᵐ x ∂μ, g x ∈ Icc (g x₀-d) (g x₀+d) :=
      Eventually.of_forall fun x => ⟨by linarith [diff x₀ x],by linarith [diff x x₀]⟩
    exact (variance_le_sq_of_bounded p mg.aemeasurable).trans_eq (by ring)
  have h : ∫ z, f z ^ 2 ∂μ.prod ν ≤ L + ∫ x, g x ^ 2 ∂μ := by
    rw [integral_prod _ hi.integrable_sq]
    have h₁ := hi.integrable_sq.integral_prod_left
    have h₂ := (integrable_const L (μ:=μ)).add hg.integrable_sq
    have e : (∫ x, (∫ y, f (x,y)^2 ∂ν) ∂μ) ≤ ∫ x, L + g x^2 ∂μ := by
      refine integral_mono h₁ h₂ ?_
      intro x
      exact sub_le_iff_le_add.mp ((variance_eq_sub (hy x)).ge.trans (a x))
    rw [integral_add (integrable_const _) hg.integrable_sq,integral_const,probReal_univ,one_smul] at e
    exact e
  rw [variance_eq_sub hg] at v
  rw [variance_eq_sub hi,integral_prod _ (hi.integrable (by norm_num))]
  change (∫ z, f z ^ 2 ∂μ.prod ν) - (∫ x, g x ∂μ)^2 ≤ _
  change (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ)^2 ≤ _ at v
  linarith

end
end CoulombR3.Section4.Averages
