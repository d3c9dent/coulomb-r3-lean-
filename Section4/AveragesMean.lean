import CoulombR3.Section4.MatchingCost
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


abbrev copies (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

variable [IsProbabilityMeasure μ]

lemma sample_ae {p : X → Prop} (h : ∀ᵐ z ∂μ, p z) (n : ℕ) :
    ∀ᵐ x ∂copies μ n, ∀ i, p (x i) :=
  ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h

lemma mean_l2 (h : MemLp g 2 μ) (n : ℕ) : MemLp (mean g) 2 (copies μ n) := by
  unfold mean
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum (f:=fun (i : Fin n) (x : Fin n → X) => g (x i)) Finset.univ
    (fun i _ => h.comp_measurePreserving (measurePreserving_eval (fun _ => μ) i))).mul_const _

lemma mean_integral [NeZero n] (h : Integrable g μ) :
    (∫ x, mean g x ∂copies μ n) = ∫ z, g z ∂μ := by
  unfold mean
  have e (i : Fin n) := measurePreserving_eval (fun _ => μ) i
  have H (i : Fin n) : Integrable (fun x => g (x i)) (copies μ n) := ((e i).integrable_comp h.aestronglyMeasurable).mpr h
  rw [integral_div,integral_finsetSum Finset.univ (fun i _ => H i)]
  have v (i : Fin n) : (∫ x, g (x i) ∂copies μ n) = ∫ z, g z ∂μ := by
    have m : (copies μ n).map (eval i) = μ := (e i).map_eq
    have b : AEStronglyMeasurable g ((copies μ n).map (eval i)) := by
      rw [m];exact h.aestronglyMeasurable
    exact (integral_map (e i).measurable.aemeasurable b).symm.trans (by rw [m])
  simp only [v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma mean_var (h : MemLp g 2 μ) (n : ℕ) :
    variance (mean g) (copies μ n) = variance g μ / n := by
  have e : (mean (n:=n) g) = fun x =>
      (n:ℝ)⁻¹ * (∑ i : Fin n, fun y : Fin n → X => g (y i)) x := by
    ext x
    simp [mean,Finset.sum_apply,div_eq_inv_mul]
  rw [e,variance_const_mul,variance_sum_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => g) (fun _ => h)]
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  field_simp

lemma mean_second [NeZero n] (h : MemLp g 2 μ) :
    (∫ x, (mean g x - ∫ z, g z ∂μ)^2 ∂copies μ n) = variance g μ / n := by
  rw [← mean_var h n,variance_eq_integral (mean_l2 h n).aemeasurable,
    mean_integral (h.integrable (by norm_num))]

lemma square_mean (h : MemLp g 2 μ) : (∫ z, g z ∂μ)^2 ≤ ∫ z, g z ^ 2 ∂μ :=
  sub_nonneg.mp ((variance_nonneg _ _).trans_eq (variance_eq_sub h))

end
end CoulombR3.Section4.Averages
