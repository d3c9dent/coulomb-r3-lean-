import CoulombR12.PolyDetails.Nested
import CoulombR12.PolyDetails.Cover

/-! Distinct leaves meet at most at endpoints, including the degenerate horizon. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem no_inside (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2) (hs : 0 < X.t₁)
    {p q : ℕ × ℕ} (hp : p ∈ leaves X δ C) (hq : q ∈ leaves X δ C)
    (le : p.1 ≤ q.1) (ne : p ≠ q) : Disjoint (inner X.t₁ p) (inner X.t₁ q) := by
  obtain ⟨p₁,p₂⟩ := Finset.mem_filter.mp hp
  have x := (valid low bound p₁).2
  have q₁ := (Finset.mem_filter.mp hq).1
  have y := (valid low bound q₁).2
  rcases le.eq_or_lt with e | l
  · have z : p.2 ≠ q.2 := fun h => ne (Prod.ext e h)
    unfold inner
    rw [←e]
    exact dyadInterval_disjoint_of_ne hs z
  obtain ⟨m,j⟩ := q
  cases m with
  | zero => simp at l
  | succ m =>
    have b := (branch_iff.mp (parent q₁)).2.2
    have psub := dyadInterval_subset_parent (horizon X) (Nat.succ_pos m)
      (show j < 2^(m+1) from y)
    have k := Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right (horizon X) (m+1) j) psub
    rw [Set.disjoint_left]
    exact fun t ht hu => b (terminal_of_subset p₂ x
      (dyadInterval_subset_of_interior_inter hs (show p.1 ≤ m from Nat.le_of_lt_succ l)
        x (parent_index y) ⟨t,ht,k hu⟩))

theorem disjoint (low : X.N⁻¹ ≤ δ)
    (bound : ∀ m j, j < 2^m → value X m j ≤ C*X.N^2)
    {p q : ℕ × ℕ} (hp : p ∈ leaves X δ C) (hq : q ∈ leaves X δ C)
    (ne : p ≠ q) : Disjoint (inner X.t₁ p) (inner X.t₁ q) := by
  rcases (horizon X).eq_or_lt with s | s
  · rw [(singleton low bound s.symm).2.2] at hp hq
    exact False.elim (ne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm))
  rcases le_total p.1 q.1 with l | l
  · exact no_inside low bound s hp hq l ne
  · exact (no_inside low bound s hq hp l ne.symm).symm

end
end CoulombR12.PolyDetails
