import CoulombR12.CoverCuts.Peel

/-! A second disjoint reduction retains both interval connections in the final forest. -/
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
lemma swap (G : SimpleGraph V) (x y : V) :
    (G.deleteIncidenceSet y).deleteIncidenceSet x =
      (G.deleteIncidenceSet x).deleteIncidenceSet y := by
  ext i j
  simp only [deleteIncidenceSet_adj]
  tauto

lemma Splits.second (s₀ : Splits L G S) (g : Good G S x) (a : G.Adj x u) (b : G.Adj x v)
    (h : Good (G.deleteIncidenceSet x) (S.erase x) y) (n : y ≠ u) (m : y ≠ v) :
    Along L ((G.deleteIncidenceSet x).deleteIncidenceSet y) ((S.erase x).erase y)
      (L s(x,u)) u v := by
  have ne := (Finset.mem_erase.mp h.1).1.symm
  have r := h.2.2
  rw [swap,Finset.erase_right_comm] at r ⊢
  exact (s₀.erase y).path r (deleteIncidenceSet_adj.mpr ⟨a,ne,n.symm⟩)
    (deleteIncidenceSet_adj.mpr ⟨b,ne,m.symm⟩) (Finset.mem_erase.mpr ⟨ne,g.1⟩)

end
end CoulombR12.CoverCuts
