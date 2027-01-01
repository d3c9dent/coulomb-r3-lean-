import CoulombR12.CoverCuts.Ground

/-! Matching the surviving kernel to a leaf, or carrying that match across a deletion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoverCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3.TwoChords.CoreGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {i j k n : ℕ} {x y z u v w : V} {S T A F : Finset V} {e f : Sym2 V}
    {J I : Set ℝ} {L : Sym2 V → Set ℝ}

omit [Fintype V] [DecidableEq V] in
lemma Along.symm (h : Along L G S J u v) : Along L G S J v u :=
  fun _ t z => (h _ t z).symm

lemma Along.incident (h : Along L G S J x v) (hx : x ∈ S) (a : G.Adj x u)
    (d : G.degree x = 1) (n : x ≠ v) : L s(x,u) = J := by
  by_contra no
  have c := h {x} (Finset.singleton_subset_iff.mpr hx) (by
    intro i j e p
    by_cases y : i = x
    · subst i
      have b := unique_adj d.le a e
      rw [b] at no
      exact (no p).elim
    by_cases z : j = x
    · subst j
      have b := unique_adj d.le a e.symm
      rw [b,Sym2.eq_swap] at no
      exact (no p).elim
    simp [y,z])
  exact n (Finset.mem_singleton.mp (c.mp (Finset.mem_singleton_self _))).symm

lemma Along.erase (h : Along L G S J u v) (hx : x ∈ S) (a : G.Adj x y)
    (d : G.degree x = 1) (i : u ≠ x) (j : v ≠ x) :
    Along L (G.deleteIncidenceSet x) (S.erase x) J u v := by
  intro A hA c
  let T := if y ∈ A then insert x A else A
  have ts : T ⊆ S := by
    have p := hA.trans (Finset.erase_subset x S)
    unfold T; split
    · exact Finset.insert_subset_iff.mpr ⟨hx,p⟩
    exact p
  have eqv (z : V) (e : z ≠ x) : z ∈ T ↔ z ∈ A := by
    unfold T;split <;> simp [e]
  have m : x ∈ T ↔ y ∈ T := by
    rw [eqv y a.ne.symm]
    have n : x ∉ A := fun z => Finset.notMem_erase _ _ (hA z)
    by_cases g : y ∈ A <;> simp [T,g,n]
  rw [←eqv _ i,←eqv _ j]
  apply h T ts
  intro p q e b
  by_cases p₀ : p = x
  · subst p
    rw [←unique_adj d.le a e]
    exact m
  by_cases q₀ : q = x
  · subst q
    rw [←unique_adj d.le a e.symm]
    exact m.symm
  rw [eqv _ p₀,eqv _ q₀]
  exact c p q (deleteIncidenceSet_adj.mpr ⟨e,p₀,q₀⟩) b

end
end CoulombR12.CoverCuts
