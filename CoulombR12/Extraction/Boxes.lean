import CoulombR12.Extraction.Redraw

/-! One change of product law for the disjoint union of old stamp boxes on an unstamped graph. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section3.Pins
open ProbabilityTheory
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {H : G.Subgraph} {μ ν : Sym2 V → Measure ℝ}
    [∀ e, IsFiniteMeasure (μ e)] [∀ e, IsFiniteMeasure (ν e)]
    {κ : Sym2 V → ℝ → Fin m} {E Q : Sym2 V → Set ℝ}
    {P : ConnStampedSubgraph G (Fin m) → Prop}
    {T N B c : ℝ} {M : ℕ}

lemma swap_boxes (D : Finset (Sym2 V)) (sub : (↑D : Set (Sym2 V)) ⊆ H.edgeSet)
    (Q : Sym2 V → Set ℝ)
    (same : ∀ i ∈ H.edgeSet, i ∉ D → μ i = ν i)
    (eq : ∀ i ∈ H.edgeSet, μ i univ = ν i univ)
    (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (mass : ∀ e ∈ D, (ν e).real univ ≤ 40 * (ν e).real (Q e)) {T : Set (Sym2 V → ℝ)}
    (lift : ∀ X ∈ stampFibre P H, ∀ x ∈ box κ E X, ∀ y, (∀ i ∈ D, y i ∈ Q i) →
      mix D (x,y) ∈ T) :
    (timeProduct μ H).real (retained P κ E H) ≤ 40^H.edgeSet.ncard * (timeProduct ν H).real T := by
  have m (e) (he : e ∈ D) : along H ν e = ν e := by simp [along,sub he]
  have card : D.card ≤ H.edgeSet.ncard := by
    simpa using Set.ncard_le_ncard sub
  have g (i) (hi : i ∉ D) : along H μ i = along H ν i := by
    by_cases j : i ∈ H.edgeSet
    · simp [along,j,same i j hi]
    simp [along,j]
  have e (i) (hi : i ∈ D) : along H μ i univ = along H ν i univ := by
    simp [along,sub hi,eq i (sub hi)]
  have u := redraw (along H μ) (along H ν) D g e Q
    (fun i hi => by rw [m _ hi]; exact mass i hi)
    (fun i hi => by
      have h := pos i (H.edgeSet_subset (sub hi))
      rw [m _ hi,measureReal_def,←eq i (sub hi)]
      exact h)
    (S:=retained P κ E H) (measurableSet_toMeasurable (timeProduct ν H) T)
    (fun x hx y hy => by
      obtain ⟨X,hX,hx⟩ := mem_iUnion₂.mp hx
      exact subset_toMeasurable _ _ (lift X hX x hx y hy))
  change _ ≤ _ * (timeProduct ν H).real _ at u
  rw [measureReal_def (μ:=timeProduct ν H) (s:=toMeasurable _ _), measure_toMeasurable] at u
  exact u.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) card)
    ENNReal.toReal_nonneg)

end
end CoulombR12.Extraction
