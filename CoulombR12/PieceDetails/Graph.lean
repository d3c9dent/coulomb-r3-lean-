import CoulombR12.PieceDetails.Pack

/-! Move between the rooted edge decomposition and connected subgraphs with the original stamps. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

lemma by_path (H : Graph) (u v : H.1.sub.verts) (p : H.1.sub.coe.Reachable u v) :
    Reach (edgeFinset H.1) u.val v.val := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact start
  | tail _ h ih => exact step ih (mem_edgeFinset.mpr h)

theorem of_connected (H : Graph) (r : H.1.sub.verts) : Rooted r.val (edgeFinset H.1) := by
  intro i j hij
  let w : H.1.sub.verts := ⟨i,H.1.sub.edge_vert (mem_edgeFinset.mp hij)⟩
  exact by_path H r w (H.2.coe r w)

def span (H : Graph) (sub : A ⊆ edgeFinset H.1) (r : V) : G.Subgraph where
  verts := {i | i = r ∨ ∃ j, s(i,j) ∈ A}
  Adj i j := s(i,j) ∈ A
  adj_sub := fun h => H.1.sub.adj_sub (mem_edgeFinset.mp (sub h))
  edge_vert := fun h => Or.inr ⟨_,h⟩
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩

lemma span_le (H : Graph) (sub : A ⊆ edgeFinset H.1) (hr : r ∈ H.1.sub.verts) :
    span H sub r ≤ H.1.sub := by
  constructor
  · rintro i (e|⟨j,hij⟩)
    · exact e.symm ▸ hr
    · exact H.1.sub.edge_vert (mem_edgeFinset.mp (sub hij))
  · intro i j hij
    exact mem_edgeFinset.mp (sub hij)

lemma span_connected (H : Graph) (sub : A ⊆ edgeFinset H.1) (root : Rooted r A) :
    (span H sub r).Connected := by
  let K := span H sub r
  let z : K.verts := ⟨r,Or.inl rfl⟩
  refine ⟨(connected_iff_exists_forall_reachable K.coe).mpr ⟨z,?_⟩⟩
  intro w
  have h : Reach A r w.val := by
    rcases w.property with e|⟨j,h⟩
    · rw [e]
      exact start
    · exact root _ _ h
  have a := h (fun i => ∃ hi : i ∈ K.verts, K.coe.Reachable z ⟨i,hi⟩)
    ⟨Or.inl rfl,Reachable.refl z⟩ (by
      rintro i j hij ⟨hi,u⟩
      have hj : j ∈ K.verts := Or.inr ⟨i, by rwa [Sym2.eq_swap]⟩
      exact ⟨hj,u.trans (Adj.reachable (show K.coe.Adj ⟨i,hi⟩ ⟨j,hj⟩ from hij))⟩)
  exact a.choose_spec

theorem restrict (H : Graph) (sub : A ⊆ edgeFinset H.1)
    (root : ∃ r, Rooted r A) :
    ∃ J : Graph, J.1 ≤ H.1 ∧ edgeFinset J.1 = A := by
  obtain ⟨r,hr⟩ := root
  have ex : ∃ z ∈ H.1.sub.verts, Rooted z A := by
    by_cases h : A.Nonempty
    · obtain ⟨i,hi⟩ := incident hr h
      exact ⟨r,H.1.sub.edge_vert (mem_edgeFinset.mp (sub hi)),hr⟩
    · obtain ⟨i,hi⟩ := H.2.nonempty
      exact ⟨i,hi,fun _ _ h' => (h ⟨_,h'⟩).elim⟩
  obtain ⟨z,hz,root⟩ := ex
  let K := span H sub z
  have hk := span_le H sub hz
  refine ⟨⟨H.1.ofSubgraph K hk,span_connected H sub root⟩,H.1.ofSubgraph_le _ hk,?_⟩
  ext e
  induction e using Sym2.ind with
  | _ i j => rw [CoulombR3.Section2.mem_edgeFinset]; rfl

end
end CoulombR12.PieceDetails
