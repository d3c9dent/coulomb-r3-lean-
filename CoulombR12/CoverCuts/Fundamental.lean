import CoulombR12.CoverCuts.Bridge

/-! A common label on each fundamental path implies the cut criterion on the full graph. -/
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

/-- Each chord and all edges of its fundamental path have the same cover
interval. Tree edges use their one-edge path. -/
def Assigned (L : Sym2 V → Set ℝ) (D G : SimpleGraph V) :=
  ∀ i j, G.Adj i j → ∃ p : D.Walk i j, ∀ e ∈ p.edges, L e = L s(i,j)

omit [Fintype V] [DecidableEq V] in
lemma each (p : D.Walk x y) {R : V → Prop}
    (c : ∀ i j, D.Adj i j → s(i,j) ∈ p.edges → (R i ↔ R j)) : R x ↔ R y := by
  induction p with
  | nil => exact Iff.rfl
  | @cons x y z a p ih =>
    rw [Walk.edges_cons] at c
    exact (c x y a (List.mem_cons_self ..)).trans
      (ih (fun _ _ b e => c _ _ b (List.mem_cons_of_mem _ e)))

omit [Fintype V] [DecidableEq V] in
lemma Assigned.transmit (m : Assigned L D G) {A T : Finset V} (J : Set ℝ)
    (f : ∀ i j, D.Adj i j → ((i ∈ T ↔ j ∈ T) ↔ (L s(i,j) = J → (i ∈ A ↔ j ∈ A))))
    (d : G.Adj x y) : (x ∈ T ↔ y ∈ T) ↔ (L s(x,y) = J → (x ∈ A ↔ y ∈ A)) := by
  obtain ⟨p,t⟩ := m x y d
  by_cases e : L s(x,y) = J
  · have h := each p (R:=fun i => (i ∈ T ↔ i ∈ A)) (by
      intro i j a b
      have q := f _ _ a
      rw [t _ b,e] at q
      tauto)
    tauto
  have h := each p (R:=fun i => i ∈ T) (by
    intro i j a b
    exact (f _ _ a).mpr fun q => (e ((t _ b).symm.trans q)).elim)
  tauto

theorem Assigned.splits (m : Assigned L D G) (tr : D.IsAcyclic) :
    Splits L G Finset.univ := by
  intro A _ J
  let E := D.edgeFinset.filter fun e => L e = J ∧ boundary A e
  have sub : ↑E ⊆ D.edgeSet := fun _ e => mem_edgeFinset.mp (Finset.mem_filter.mp e).1
  obtain ⟨T,c⟩ := realize tr E sub
  refine ⟨T,Finset.subset_univ _,fun _ _ a => m.transmit J ?_ a⟩
  intro i j u
  have p := c _ _ u
  have t : s(i,j) ∈ D.edgeFinset := mem_edgeFinset.mpr u
  simp only [boundary_pair,E,Finset.mem_filter,t,true_and] at p
  tauto

omit [Fintype V] [DecidableEq V] in
lemma assigned_of_chords
    (ch : ∀ i j, G.Adj i j → ¬D.Adj i j →
      ∃ p : D.Walk i j, ∀ e ∈ p.edges, L e = L s(i,j)) : Assigned L D G := by
  intro i j a
  by_cases d : D.Adj i j
  · exact ⟨Walk.cons d Walk.nil,by simp⟩
  exact ch i j a d

end
end CoulombR12.CoverCuts
