import CoulombR12.TraversalDetails.Below

/-! Build a tree satisfying the original test on every leaf and bound its number of leaves by the actual number of nodes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TraversalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}

theorem build (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2)
    (h : (m,j) ∈ nodes X δ C)
    {d : ℕ} (top : ceiling X ≤ m+d) :
    ∃ T : DyadicTree, legal X.t₁ X.N δ C X T m j ∧
      ∀ p ∈ DyadicTree.leafPositions T m j, p ∈ leaves X δ C := by
  induction d generalizing m j with
  | zero =>
    have w := (valid low bound h).2
    have z := short low w (bound m j w) (deepest X top)
    refine ⟨.leaf,?_,?_⟩
    · rw [legal]; exact ⟨dyad_sub X w,leaf low (bound m j w) z⟩
    · simp only [DyadicTree.leafPositions,List.mem_singleton]
      rintro _ rfl
      exact Finset.mem_filter.mpr ⟨h,z⟩
  | succ d ih =>
    have w := valid low bound h
    by_cases z : terminal X δ C m j
    · refine ⟨.leaf,?_,?_⟩
      · rw [legal]; exact ⟨dyad_sub X w.2,leaf low (bound m j w.2) z⟩
      · simp only [DyadicTree.leafPositions,List.mem_singleton]
        rintro _ rfl
        exact Finset.mem_filter.mpr ⟨h,z⟩
    obtain ⟨u,v⟩ := children (branch_iff.mpr ⟨w.1,w.2,z⟩)
    obtain ⟨l,x,a⟩ := ih u (by omega)
    obtain ⟨r,y,b⟩ := ih v (by omega)
    refine ⟨.node l r,by rw [legal];exact ⟨x,y⟩,?_⟩
    rw [DyadicTree.leafPositions]
    exact fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

theorem exists_tree (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2) :
    ∃ T : DyadicTree, legal X.t₁ X.N δ C X T 0 0 ∧ T.leaves ≤ (nodes X δ C).card := by
  obtain ⟨T,h,r⟩ := build low bound (root X δ C) (d:=ceiling X) (by simp)
  refine ⟨T,h,?_⟩
  have sub : (DyadicTree.leafPositions T 0 0).toFinset ⊆ nodes X δ C :=
    fun p hp => (Finset.mem_filter.mp (r p (List.mem_toFinset.mp hp))).1
  have c := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup (descendants T 0 0).1,DyadicTree.leafPositions_length] at c

end
end CoulombR12.TraversalDetails
