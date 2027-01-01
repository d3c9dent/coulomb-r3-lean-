import CoulombR3.Section3.RetainFree

/-! Prune arbitrary free leaves without reindexing vertices. Connectivity on the remaining vertices and excess two are preserved at every step. -/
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

/-- Only S is active. Isolated vertices left behind by the deletion of leaves are ignored. -/
structure Active (G : SimpleGraph V) (S : Finset V) : Prop where
  inside : ∀ ⦃x y⦄, G.Adj x y → x ∈ S
  links : ∀ z ∈ S, Ground G (S.erase z)
  count : G.edgeFinset.card = S.card + 1

lemma start (h : Twice G) : Active G Finset.univ :=
  ⟨fun _ _ _ => Finset.mem_univ _,fun z _ => grounded h.conn (Finset.notMem_erase _ _),
    by simpa only [Finset.card_univ] using h.count⟩

lemma pos (h : Active G S) (a : x ∈ S) : 0 < G.degree x := by
  obtain ⟨f,u⟩ := Finset.card_pos.mp (show 0 < G.edgeFinset.card by rw [h.count];omega)
  obtain ⟨⟨i,j⟩,rfl⟩ := f.exists_rep
  have v : G.Adj i j := edge_iff.mp u
  by_cases xi : x = i
  · exact (G.degree_pos_iff_exists_adj x).mpr ⟨j,xi ▸ v⟩
  exact (h.links i (h.inside v)).pos (Finset.mem_erase.mpr ⟨xi,a⟩)

lemma erase (h : Active G S) (m : x ∈ S) (d : G.degree x = 1) :
    Active (G.deleteIncidenceSet x) (S.erase x) := by
  refine ⟨fun i j a => ?_,fun z u => ?_,?_⟩
  · obtain ⟨a,hi,hj⟩ := deleteIncidenceSet_adj.mp a
    exact Finset.mem_erase.mpr ⟨hi,h.inside a⟩
  · obtain ⟨n,k⟩ := Finset.mem_erase.mp u
    rw [Finset.erase_right_comm]
    exact (h.links z k).on_edges.peel (fun _ h => h) (Finset.mem_erase.mpr ⟨n.symm,m⟩)
      (fun _ _ a b => unique_adj d.le (edge_iff.mp a) (edge_iff.mp b))
  have e : (G.deleteIncidenceSet x).edgeFinset.card =
      G.edgeFinset.card - G.degree x := by
    convert G.card_edgeFinset_deleteIncidenceSet x using 1
    congr!
  refine Eq.trans (b := G.edgeFinset.card - G.degree x) (by convert e using 1; congr!) ?_
  rw [h.count,Finset.card_erase_of_mem m,d]
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨_,m⟩)
  omega

inductive Prune : SimpleGraph V → Finset V → SimpleGraph V → Finset V → Prop
  | stop (G : SimpleGraph V) (S : Finset V) : Prune G S G S
  | peel {G : SimpleGraph V} {S : Finset V} {x : V} {D : SimpleGraph V} {T : Finset V} :
      x ∈ S → G.degree x = 1 → Prune (G.deleteIncidenceSet x) (S.erase x) D T → Prune G S D T

theorem prune (h : Active G S) :
    ∃ D T, Prune G S D T ∧ Active D T ∧ Full D T := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    by_cases b : Full G S
    · exact ⟨G,S,.stop ..,h,b⟩
    unfold Full at b
    push Not at b
    obtain ⟨x,m,d⟩ := b
    have one : G.degree x = 1 := by have := pos h m;omega
    obtain ⟨D,T,p,u,f⟩ := ih _ (Finset.erase_ssubset m) (erase h m one)
    exact ⟨D,T,.peel m one p,u,f⟩

end
end CoulombR12.CoreShape
