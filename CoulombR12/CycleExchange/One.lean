import CoulombR12.Volume.Tensor

/-! Disintegrate a product of possibly different sigma-finite laws at one coordinate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleExchange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [MeasurableSpace Y] {i : I} {μ ν : I → Measure X} [∀ j, SigmaFinite (μ j)]
    [∀ j, SigmaFinite (ν j)] {ρ : Measure Y} [SFinite ρ]
    {f g : Y × (I → X) → ℝ≥0∞} {K : ℝ≥0∞}

abbrev others (i : I) := Finset.univ.erase i

def back (i : I) (v : others i → X) (q : X) (j : I) :=
  if e : j ∈ others i then v ⟨j,e⟩ else q

omit [MeasurableSpace X] in
lemma back_self (v : others i → X) (q : X) : back i v q i = q := by
  simp [back,others]

omit [MeasurableSpace X] in
lemma back_ne (v : others i → X) (q : X) (j : others i) : back i v q j.val = v j :=
  dite_eq_left j.property

omit [MeasurableSpace X] in
lemma back_update (v : others i → X) (a q : X) :
    update (back i v a) i q = back i v q := by
  funext j
  by_cases h : j = i
  · subst j; rw [update_self,back_self]
  have e : j ∈ others i := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  rw [update_of_ne h,back,back,dite_eq_left e,dite_eq_left e]

lemma back_m (i : I) : Measurable (uncurry (back (X:=X) i)) := by
  apply Measurable.of_eval
  intro j
  by_cases e : j ∈ others i
  · simpa only [uncurry,back,dite_eq_left e, Function.comp_def] using
      ((measurable_pi_apply (⟨j,e⟩ : others i)).comp
        (measurable_fst (α:=others i → X) (β:=X)))
  simpa only [uncurry,back,dite_eq_right e] using (measurable_snd (α:=others i → X) (β:=X))

theorem preserves (μ : I → Measure X) [∀ j, SigmaFinite (μ j)] (i : I) :
    MeasurePreserving (uncurry (back i))
      ((Measure.pi (fun j : others i => μ j)).prod (μ i)) (Measure.pi μ) := by
  refine ⟨back_m i, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  have a : uncurry (back (X:=X) i) ⁻¹' Set.pi univ s =
      (Set.pi univ fun j : others i => s j) ×ˢ s i := by
    ext ⟨v,q⟩
    constructor
    · intro h
      constructor
      · intro j _
        change v j ∈ s j.val
        rw [←back_ne v q j]
        exact h j.val (mem_univ _)
      change q ∈ s i
      have y : back i v q i ∈ s i := h i (mem_univ _)
      rwa [back_self] at y
    rintro ⟨g,h⟩ j _
    change back i v q j ∈ s j
    by_cases u : j = i
    · subst j; rwa [back_self]
    have e : j ∈ others i := Finset.mem_erase.mpr ⟨u,Finset.mem_univ _⟩
    exact (back_ne v q ⟨j,e⟩).symm ▸ g ⟨j,e⟩ (mem_univ _)
  rw [Measure.map_apply (back_m i) (MeasurableSet.pi countable_univ (fun j _ => hs j)),
    a,Measure.prod_prod,Measure.pi_pi,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact congrArg (· * μ i (s i)) (Finset.prod_coe_sort (others i) (fun j => μ j (s j)))

end
end CoulombR12.CycleExchange
