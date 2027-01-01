import CoulombR12.Classical.Window

/-! Comparing stopped witnesses along increasing prefixes, without measurability of the choice of witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

lemma countable (S : Set ℝ) : IsCountablyGenerated (atTop : Filter S) := by
  obtain (h | ⟨x, hx⟩) := Set.eq_empty_or_nonempty {x : S | IsTop x}
  · obtain ⟨s, sc, hs⟩ := TopologicalSpace.exists_countable_dense S
    have g : atTop = generate (Ici '' s) := by
      refine atTop_eq_generate_of_not_bddAbove fun ⟨x, hx⟩ ↦ ?_
      simp only [eq_empty_iff_forall_notMem, IsTop, mem_ofPred_eq, not_forall, not_le] at h
      obtain ⟨y, hy, hxy⟩ := hs.exists_mem_open isOpen_Ioi (h x)
      exact (hx hy).not_gt hxy
    rw [g]
    exact ⟨_, sc.image _, rfl⟩
  · rw [atTop_eq_pure_of_isTop (show IsTop x from hx)]
    exact isCountablyGenerated_pure x

lemma past {X : Type u} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (T : s → ℝ) (Y : ℝ≥0∞)
    (h : ∀ i : s, μ {x | ∃ j : s, j.val = x ∧ T j ≤ T i} ≤ Y) :
    μ s ≤ Y := by
  let g (i : Set.range T) := {x | ∃ j : s, j.val = x ∧ T j ≤ i.val}
  have mon : Monotone g := by
    rintro i j e x ⟨k,rfl,b⟩
    exact ⟨k,rfl,b.trans e⟩
  have total : s ⊆ ⋃ i, g i := by
    intro x hx
    let j : s := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨⟨T j,j,rfl⟩,j,rfl,le_rfl⟩
  refine (measure_mono total).trans ?_
  let := countable (Set.range T)
  rw [mon.measure_iUnion]
  refine iSup_le ?_
  rintro ⟨_,i,rfl⟩
  exact h i

end
end CoulombR12.ChordFlight
