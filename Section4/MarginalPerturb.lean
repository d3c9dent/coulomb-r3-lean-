import CoulombR3.Section4.MarginalRegularize
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


lemma product_minor {f g : PhasePoint → ℝ} (mf : Measurable f) (mg : Measurable g)
    [IsProbabilityMeasure (phaseDensity g)] (ap : 0 ≤ a) (h : ∀ z, a*f z ≤ g z)
    (m : MeasurableSet A) :
    a^k * (copies (phaseDensity f) k).real A ≤ (copies (phaseDensity g) k).real A := by
  have b : ENNReal.ofReal (a^k) * copies (phaseDensity f) k A ≤ copies (phaseDensity g) k A := by
    rw [product_density mf,product_density mg,withDensity_apply _ m,withDensity_apply _ m,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    have e := Finset.prod_le_prod (s:=Finset.univ) fun (i : Fin k) _ =>
      ENNReal.ofReal_le_ofReal (h (x i))
    simp only [ENNReal.ofReal_mul ap,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at e
    rw [ENNReal.ofReal_pow ap]
    exact e
  have v := ENNReal.toReal_mono (measure_ne_top _ _) b
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ap _)] at v
  exact v

lemma inverse_charge (w : 0 ≤ s) (k : ℕ) :
    1 - ((1+s)⁻¹)^k ≤ k*s := by
  have l : 0 < 1+s := by positivity
  have v : 0 < (1+s)⁻¹ := by positivity
  have h := one_add_mul_le_pow (show -2 ≤ (1+s)⁻¹-1 by linarith) k
  rw [add_sub_cancel] at h
  have b : 1-(1+s)⁻¹ ≤ s := by
    rw [sub_le_comm,←one_div,le_div_iff₀ l]
    nlinarith [sq_nonneg s]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg k)]

theorem regular_tv (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (k : ℕ) :
    tv (copies (referenceLaw B t R η) k) (copies (law B t) k) ≤ min 1 (k*η*size R) := by
  have := prob ht
  have h := reference_prob ht R ep
  have r : IsProbabilityMeasure (phaseDensity (regular B t R η)) := h
  refine le_min (tv_one _ _) ?_
  rw [tv_swap,mul_assoc]
  have v := normalizer_pos R ep
  apply le_trans _ (inverse_charge (mul_nonneg ep (size_nn R)) k)
  apply tv_lower
  · intro A m
    apply product_minor (B.hf_meas t) (regular_m B t R η) (inv_nonneg.mpr v.le) _ m
    intro z
    rw [regular,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pad_nn R ep z)) (by positivity)
  exact pow_le_one₀ (inv_nonneg.mpr v.le) (inv_le_one_of_one_le₀ (normalizer_one R ep))

end
end CoulombR3.Section4.Marginal
