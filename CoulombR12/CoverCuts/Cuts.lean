import CoulombR3.Section3.CoreRankOrder

/-! A cut criterion for using independent short intervals on cycles connected by bridges. -/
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

/-- Projecting a vertex cut onto any one cover interval still gives a cut.
The vertices outside S are all grounded. This expresses constancy of the
cover interval on each circuit, including circuits through ground. -/
def Splits (L : Sym2 V → Set ℝ) (G : SimpleGraph V) (S : Finset V) :=
  ∀ A : Finset V, A ⊆ S → ∀ J : Set ℝ, ∃ T : Finset V, T ⊆ S ∧
    ∀ i j, G.Adj i j →
      ((i ∈ T ↔ j ∈ T) ↔ (L s(i,j) = J → (i ∈ A ↔ j ∈ A)))

/-- Connectivity in the grounded subgraph of edges using J. -/
def Along (L : Sym2 V → Set ℝ) (G : SimpleGraph V) (S : Finset V)
    (J : Set ℝ) (u v : V) :=
  ∀ A : Finset V, A ⊆ S →
    (∀ i j, G.Adj i j → L s(i,j) = J → (i ∈ A ↔ j ∈ A)) →
    (u ∈ A ↔ v ∈ A)

omit [Fintype V] [DecidableEq V] in
lemma constant (G : SimpleGraph V) (S : Finset V) (I : Set ℝ) :
    Splits (fun _ => I) G S := by
  intro A h J
  by_cases i : I = J
  · exact ⟨A,h,fun _ _ _ => by simp [i]⟩
  exact ⟨∅,Finset.empty_subset _,fun _ _ _ => by simp [i]⟩

omit [Fintype V] [DecidableEq V] in
lemma Splits.mono (s : Splits L G S) (d : D ≤ G) : Splits L D S := by
  intro A h J
  obtain ⟨T,t,r⟩ := s A h J
  exact ⟨T,t,fun _ _ a => r _ _ (d a)⟩

omit [Fintype V] in
lemma Splits.erase (s : Splits L G S) (x : V) :
    Splits L (G.deleteIncidenceSet x) (S.erase x) := by
  intro A h J
  obtain ⟨T,t,r⟩ := s A (h.trans (Finset.erase_subset ..)) J
  refine ⟨T.erase x,Finset.erase_subset_erase x t,?_⟩
  intro i j a
  obtain ⟨b,c,d⟩ := deleteIncidenceSet_adj.mp a
  simpa only [Finset.mem_erase,ne_eq,c,d,not_false_eq_true,true_and] using r i j b

omit [Fintype V] [DecidableEq V] in
lemma cut_empty (g : Ground G S) (sub : T ⊆ S)
    (agree : ∀ i j, G.Adj i j → (i ∈ T ↔ j ∈ T)) (u : V) : u ∉ T := by
  intro hu
  obtain ⟨i,a,j,b,d⟩ := g T sub ⟨u,hu⟩
  exact b ((agree i j d).mp a)

omit [Fintype V] in
lemma cut_off (g : Ground (G.deleteIncidenceSet x) (S.erase x)) (sub : T ⊆ S)
    (agree : ∀ i j, G.Adj i j → i ≠ x → j ≠ x → (i ∈ T ↔ j ∈ T))
    (n : u ≠ x) : u ∉ T := by
  have h : u ∉ T.erase x := by
    refine cut_empty g (Finset.erase_subset_erase x sub) ?_ _
    intro i j d
    obtain ⟨a,r,t⟩ := deleteIncidenceSet_adj.mp d
    simpa only [Finset.mem_erase,ne_eq,r,t,not_false_eq_true,true_and] using agree i j a r t
  exact fun m => h (Finset.mem_erase.mpr ⟨n,m⟩)

end
end CoulombR12.CoverCuts
