import CoulombR12.Jump.Pulse

/-! Elementary decompositions of measurable sections. Each half of a split keeps all restrictions from the original event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {B E : Set α}
    {b c : ℝ≥0∞} {h : ℝ}

theorem separate (_m : MeasurableSet E) (_a : MeasurableSet B)
    (l : μ (E ∩ B) ≤ b) (r : μ (E \ B) ≤ c) : μ E ≤ b + c := by
  refine (measure_mono (t:=(E ∩ B) ∪ (E \ B)) ?_).trans
    ((measure_union_le ..).trans (add_le_add l r))
  intro x t
  by_cases j : x ∈ B
  · exact Or.inl ⟨t,j⟩
  exact Or.inr ⟨t,j⟩

lemma any_sign {P : ℝ → Set α} (i : ∀ r, MeasurableSet (P r)) :
    MeasurableSet {x | ∃ r, signed h r ∧ x ∈ P r} := by
  simp only [signed,or_and_right,exists_or,exists_eq_left]
  exact (i h).union (i (-h))

theorem signs {P : ℝ → Set α} (m : MeasurableSet E) (a : ∀ r, MeasurableSet (P r))
    (g : ∀ x ∈ E, ∃ r, signed h r ∧ x ∈ P r)
    (f : ∀ r, signed h r → ∀ S ⊆ E, MeasurableSet S → S ⊆ P r → μ S ≤ b) :
    μ E ≤ b+b := by
  refine separate m (a h)
    (f h (Or.inl rfl) _ inter_subset_left (m.inter (a h)) inter_subset_right)
    (f (-h) (Or.inr rfl) _ sdiff_subset (m.diff (a h)) ?_)
  intro y j
  obtain ⟨r,u,b⟩ := g y j.1
  rcases u with rfl|rfl
  · exact (j.2 b).elim
  exact b


end
end CoulombR12.Jump
