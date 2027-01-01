import CoulombR12.CoreShape.Prune

/-! Incidences on an arbitrary set of remaining edges. Each selected edge uses one incidence at each of its two distinct endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreShape
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open SimpleGraph CoulombR3.Section3.TwoChords.CoreGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z i j : V} {S T : Finset V} {E A F : Finset (Sym2 V)}
    {e : Sym2 V}

def ports (A : Finset (Sym2 V)) (x : V) := A.filter fun e => x ∈ e

def n (A : Finset (Sym2 V)) (x : V) := (ports A x).card

lemma mono (h : E ⊆ A) : ports E x ⊆ ports A x :=
  fun _ a => Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp a).1,(Finset.mem_filter.mp a).2⟩

lemma le (h : E ⊆ A) : n E x ≤ n A x := Finset.card_le_card (mono h)

lemma all_edges (G : SimpleGraph V) (x : V) : n G.edgeFinset x = G.degree x := by
  unfold n ports
  rw [← G.incidenceFinset_eq_filter,G.card_incidenceFinset_eq_degree]

lemma upper (h : A ⊆ G.edgeFinset) : n A x ≤ G.degree x :=
  (le h).trans_eq (all_edges G x)

lemma remove (h : E ⊆ A) : n (A \ E) x = n A x - n E x := by
  have q : ports (A \ E) x = ports A x \ ports E x := by
    ext e
    simp only [ports,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  unfold n
  rw [q,Finset.card_sdiff_of_subset (mono h)]

def δ (x y : V) : ℕ := if x = y then 1 else 0

lemma identity (x : V) : δ x x = 1 := by simp [δ]
lemma other (h : x ≠ y) : δ x y = 0 := by simp [δ,h]

lemma add_edge (d : x ≠ y) (m : s(x,y) ∉ E) (i : V) :
    n (insert s(x,y) E) i = n E i + δ i x + δ i y := by
  have a : s(x,y) ∉ ports E i := fun h => m (Finset.mem_filter.mp h).1
  unfold ports at a
  by_cases ix : i = x
  · subst i
    simp [n,ports,Finset.filter_insert,a,δ,d]
  by_cases iy : i = y
  · subst i
    simp [n,ports,Finset.filter_insert,a,δ,ix]
  simp [n,ports,Finset.filter_insert,Sym2.mem_iff,ix,iy,δ]

lemma atom (d : x ≠ y) (i : V) : n {s(x,y)} i = δ i x + δ i y := by
  simpa [show n (∅ : Finset (Sym2 V)) i = 0 by simp [n,ports]] using
    add_edge d (Finset.notMem_empty _) i

lemma from_port (h : e ∈ ports A x) : ∃ y, e = s(x,y) ∧ s(x,y) ∈ A := by
  obtain ⟨⟨i,j⟩,rfl⟩ := e.exists_rep
  have ⟨m,d⟩ := Finset.mem_filter.mp h
  rcases Sym2.mem_iff.mp d with rfl|rfl
  · exact ⟨j,rfl,m⟩
  · exact ⟨i,Sym2.eq_swap,Sym2.eq_swap ▸ m⟩

lemma incident (m : s(x,y) ∈ A) : 0 < n A x :=
  Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨m,by simp⟩⟩

end
end CoulombR12.CoreShape
