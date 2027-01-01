import CoulombR12.CycleExchange.Fold

/-! Integrate the original pin that selects a force while pricing the remaining variables with a reference law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMixture
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [MeasurableSpace Y] {i : I} {μ ν : I → Measure X} [∀ j, SigmaFinite (μ j)]
    [∀ j, SigmaFinite (ν j)] {ρ : Measure Y}
    {f g : Y × (I → X) → ℝ≥0∞} {K : ℝ≥0∞}
open CycleExchange
variable [Nonempty X] [SigmaFinite ρ] {p : ℝ≥0∞} {U : Set X}
  {φ : X → Y × (I → X) → ℝ≥0∞}

lemma mix (m : Measurable (uncurry φ)) (free : ∀ q, skips i (φ q))
    (same : ∀ j, j ≠ i → μ j = ν j) (norm : p * ν i univ = 1) :
    (∫⁻ z, φ (z.2 i) z ∂ρ.prod (Measure.pi μ)) ≤
      p*(∫⁻ q, ∫⁻ z, φ q z ∂ρ.prod (Measure.pi ν) ∂μ i) := by
  let b := fun z => ∫⁻ q, φ q z ∂μ i
  have mb : Measurable b := m.lintegral_prod_left'
  have a : Measurable (fun z : Y × (I → X) => φ (z.2 i) z) :=
    m.comp (f:=fun z : Y × (I → X) => (z.2 i,z)) (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_id)
  rw [lintegral_lintegral_swap m.aemeasurable,←lintegral_const_mul _ mb]
  refine compare a (measurable_const.mul mb) same ?_
  intro y x
  dsimp only [b]
  simp_rw [update_self,free _ _ x]
  rw [lintegral_const,mul_comm p,mul_assoc,norm,mul_one]

lemma charge (m : Measurable (uncurry φ)) (free : ∀ q, skips i (φ q))
    (same : ∀ j, j ≠ i → μ j = ν j) (norm : p * ν i univ = 1)
    (u : MeasurableSet U) (pay : ∀ q ∈ U, (∫⁻ z, φ q z ∂ρ.prod (Measure.pi ν)) ≤ K) :
    (∫⁻ z, (if z.2 i ∈ U then φ (z.2 i) z else 0) ∂ρ.prod (Measure.pi μ)) ≤
      p * (K * μ i U) := by
  let ψ := fun q z => U.indicator (fun q => φ q z) q
  have j : Measurable (uncurry ψ) := by
    change Measurable (fun y : X × (Y × (I → X)) => U.indicator (fun q => φ q y.2) y.1)
    simpa only [Set.indicator,uncurry_def] using
      (Measurable.ite (measurable_fst u) m (measurable_const (a:= (0:ℝ≥0∞))))
  have e (q) : skips i (ψ q) := by
    intro y x t
    simp only [ψ,indicator,free q y x t]
  refine (mix j e same norm).trans (mul_le_mul_right ?_ _)
  rw [← setLIntegral_const,←lintegral_indicator u]
  apply lintegral_mono
  intro q
  by_cases h : q ∈ U
  · simp only [ψ,indicator_of_mem h]
    exact pay q h
  simp [ψ,h]

end
end CoulombR12.CycleMixture
