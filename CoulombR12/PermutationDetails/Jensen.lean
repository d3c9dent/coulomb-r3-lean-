import CoulombR12.PermutationDetails.Statistics

/-! Finite Jensen and averaging for an independent uniform shuffle. The square inequality is applied about an arbitrary reference value. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PermutationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3
open CoulombR3.Section4.Energy (pe pot link Edge same diag link_m link_nn)
open CoulombR3.Section4.Matching (mean)
open CoulombR3.Section4.Averages (copies mean_second mean_l2 mean_integral)
open CoulombR3.Section4.Marginal (group block Partition group_preserve)
open ProbabilityTheory
variable {n m : ℕ} {x : State n} {i j l k : Fin n} {B : IntervalBackground} {p C : ℝ}
set_option linter.unusedSectionVars false

variable {I X : Type} [Fintype I] [Nonempty I] [MeasurableSpace X] {μ : Measure X}

lemma square (f : Shuffles n → ℝ) (c : ℝ) :
    (avg f - c)^2 ≤ avg (fun σ => (f σ-c)^2) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
    (fun σ : Shuffles n => f σ-c)
  simp only [one_mul,one_pow,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at cs
  have h := size_pos n
  unfold avg
  rw [div_sub' h.ne',div_pow,div_le_div_iff₀ (by positivity) h]
  rw [sq (Fintype.card (Shuffles n):ℝ)]
  convert mul_le_mul_of_nonneg_right cs h.le using 1;ring

lemma power (h : 1 ≤ p) (f : I → ℝ) (nn : ∀ i, 0 ≤ f i) :
    ((∑ i, f i)/(Fintype.card I:ℝ))^p ≤
      (∑ i, f i^p)/(Fintype.card I:ℝ) := by
  have u : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have w : (∑ _ : I, (Fintype.card I:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ u.ne']
  have y := (convexOn_rpow h).map_sum_le (w:=fun _ : I => (Fintype.card I:ℝ)⁻¹)
    (p:=f) (fun _ _ => by positivity) w (fun i _ => nn i)
  simpa only [smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul] using y

lemma arithmetic (g : I → X → ℝ)
    (b : ∀ i, Integrable (g i) μ ∧ (∫ x, g i x ∂μ) ≤ C) :
    Integrable (fun x => (∑ i, g i x)/(Fintype.card I:ℝ)) μ ∧
    (∫ x, (∑ i, g i x)/(Fintype.card I:ℝ) ∂μ) ≤ C := by
  have hg := fun i (_ : i ∈ Finset.univ) => (b i).1
  refine ⟨(integrable_finsetSum _ hg).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hg,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (b i).2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

lemma jensen (g : I → X → ℝ) {f : X → ℝ} (m : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ (∑ i, g i x)/(Fintype.card I:ℝ))
    (b : ∀ i, Integrable (g i) μ ∧ (∫ x, g i x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have a := arithmetic g b
  have q : Integrable f μ := a.1.mono' m.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (nn x)).le.trans (h x))
  exact ⟨q,(integral_mono q a.1 h).trans a.2⟩

end
end CoulombR12.PermutationDetails
