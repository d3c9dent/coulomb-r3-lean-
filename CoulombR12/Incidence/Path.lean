import CoulombR12.Incidence.Map

/-! The path of a present chord and either one or two further edges meeting it are connected and acyclic even when an extra edge was already on the path. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Incidence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
  {i j v w x y z o : V} {G H : SimpleGraph V} {σ : V → Fin n}
  {a T L N κ : ℝ} {c : Sym2 V}
open CoulombR3.Section3 Sync

omit [Fintype V] [DecidableEq V] in
lemma active {P : SimpleGraph V} {l : G.Walk x y}
    (t : l.support.IsChain P.Adj) : ∀ e ∈ l.edges, e ∈ P.edgeSet := by
  induction l with
  | nil => simp
  | @cons a b c u l ih =>
    rw [Walk.support_cons] at t
    have r : P.Adj a b := by
      cases l with
      | nil => simpa using t
      | cons => rw [Walk.support_cons,List.isChain_cons_cons] at t; exact t.1
    rw [Walk.edges_cons]
    exact List.forall_mem_cons.mpr ⟨r,ih t.tail⟩

lemma path {t : G.IsTree} {P : SimpleGraph V} (e : IsPresentChord G t P c)
    (k : chordCycleLen G c ≤ 300) :
    ∃ A : G.Subgraph, A.Connected ∧ A.edgeSet.ncard ≤ 300 ∧
      A.verts = ↑(chordCycleVerts G t c) ∧ A.edgeSet ⊆ P.edgeSet := by
  obtain ⟨x,y,rfl,_,_,_,u⟩ := e
  let l := treePath G t x y
  have a : l.toSubgraph.verts = ↑(chordCycleVerts G t s(x,y)) := by
    ext i
    simp only [Walk.mem_verts_toSubgraph,Finset.mem_coe,chordCycleVerts,
      Sym2.lift_mk,List.mem_toFinset]
    rfl
  refine ⟨l.toSubgraph,l.toSubgraph_connected,?_,a,fun _ b => active u _ (l.mem_edges_toSubgraph.mp b)⟩
  have b := count l.toSubgraph_connected t.2
  rw [a,Set.ncard_coe_finset] at b
  have h := (chordCycleVerts_card_le G t s(x,y)).trans k
  omega

omit [Fintype V] [DecidableEq V] in
lemma attach {A : G.Subgraph} (conn : A.Connected) (m : i ∈ A.verts) (h : G.Adj i j) :
    ∃ B : G.Subgraph, B.Connected ∧ B.edgeSet.ncard ≤ A.edgeSet.ncard + 1 ∧
      A.verts ⊆ B.verts ∧ B.edgeSet = A.edgeSet ∪ {s(i,j)} := by
  let B := A ⊔ G.subgraphOfAdj h
  have e : B.edgeSet = A.edgeSet ∪ {s(i,j)} := by
    unfold B; rw [Subgraph.edgeSet_sup,edgeSet_subgraphOfAdj]
  refine ⟨B,Subgraph.connected_sup conn.preconnected
    (Subgraph.subgraphOfAdj_connected h).preconnected ⟨i,m,by simp⟩,?_,subset_union_left,e⟩
  rw [e]
  simpa using ncard_union_le A.edgeSet {s(i,j)}

end
end CoulombR12.Incidence
