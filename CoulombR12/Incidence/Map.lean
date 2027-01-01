import CoulombR12.Comparison.History

/-! Label any connected part of the abstract forest on the actual vertex set. The edge count is preserved by injectivity. -/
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

theorem count {A : G.Subgraph} (u : A.Connected) (f : G.IsAcyclic) :
    A.edgeSet.ncard + 1 = A.verts.ncard := by
  have c := (isTree_iff_connected_and_card.mp ⟨u.coe,f.subgraph _⟩).2
  rw [Nat.card_coe_set_eq,coe_edgeSet_ncard,Nat.card_coe_set_eq] at c
  exact c

theorem label (s : Injective σ) {A : G.Subgraph} (u : A.Connected) (f : G.IsAcyclic) :
    ∃ D : (⊤ : SimpleGraph (Fin n)).Subgraph, D.Connected ∧ D.coe.IsAcyclic ∧
      D.verts = σ '' A.verts ∧ D.edgeSet = Sym2.map σ '' A.edgeSet ∧
      D.edgeSet.ncard = A.edgeSet.ncard := by
  let p := (⟨σ,fun h => s.ne h.ne⟩ : G →g (⊤ : SimpleGraph (Fin n)))
  let D := Subgraph.map p A
  have d : D.verts = σ '' A.verts := rfl
  have t : D.edgeSet = Sym2.map σ '' A.edgeSet := by
    unfold D
    rw [Subgraph.edgeSet_map]
    rfl
  have l : D.edgeSet.ncard = A.edgeSet.ncard := by
    rw [t,ncard_image_of_injective _ (Sym2.map.injective s)]
  let g : A.coe →g D.coe :=
    ⟨fun i => ⟨σ i,⟨i,i.property,rfl⟩⟩,fun {i j} m => ⟨i,j,m,rfl,rfl⟩⟩
  have b : Surjective g := by
    rintro ⟨x,hx⟩
    rw [d] at hx
    obtain ⟨i,h,rfl⟩ := hx
    exact ⟨⟨i,h⟩,rfl⟩
  have k : D.Connected := ⟨SimpleGraph.Connected.map g b u.coe⟩
  refine ⟨D,k,?_,d,t,l⟩
  apply Stop.ac_of_card k
  rw [l,d,ncard_image_of_injective _ s]
  exact count u f

end
end CoulombR12.Incidence
