import CoulombR12.Tree.Project
import CoulombR3.Section2.RoughIncident

/-! Reconstruction from the projected pins. Every path vertex, including the vertex closest to the root, retains its full trajectory. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Tree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
    {U : SimpleGraph V} {ht : U.IsTree} [DecidableRel U.Adj] {root : V}
    {ν : V → Measure RoughPin}
    {E E' : Set (V → RoughPin)} {M c : ℝ≥0∞} {e f : Sym2 V} {L : List (Sym2 V)}

variable {a b : ℝ} {g : (V → RoughPin) → RoughVertexForces V a b}

def localForces (U : SimpleGraph V) (ht : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : (V → RoughPin) → RoughVertexForces V a b) :=
  ∀ p q x, p x = q x →
    (∀ y (hy : 0 < U.dist root y), treeParent U ht root y hy = x → p y = q y) →
    (g p).force x = (g q).force x

lemma realizable (h : localForces U ht root g) {p : V → RoughPin}
    (a : p ∈ extend (visible U ht root e) E) :
    ∃ q ∈ E, ∀ x ∈ ancestors U ht root e,
      p x = q x ∧ (g p).force x = (g q).force x := by
  obtain ⟨q,t,m⟩ := a
  have b : ∀ x ∈ visible U ht root e, p x = q x := fun x hx => congrFun m.symm ⟨x,hx⟩
  refine ⟨q,t,fun x hx => ⟨b x (.inl hx),h _ _ x (b x (.inl hx)) ?_⟩⟩
  intro y hy z
  exact b y (.inr ⟨hy,z.symm ▸ hx⟩)

theorem trajectories (h : localForces U ht root g) {p : V → RoughPin}
    (u : p ∈ extend (visible U ht root e) E) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (α : V → PhasePoint) :
    ∃ q ∈ E, ∀ x ∈ chordCycleVerts U ht e, p x = q x ∧ (g p).force x = (g q).force x ∧ ∀ t,
      (roughArrayForest U ht root (g p) h0 ∅ p).vertexAt B h0 ((g p).integrable x) α x t =
      (roughArrayForest U ht root (g q) h0 ∅ q).vertexAt B h0 ((g q).integrable x) α x t := by
  obtain ⟨q,t,m⟩ := realizable h u
  refine ⟨q,t,?_⟩
  intro x hx
  have v := m x ⟨x,hx,(treePath U ht root x).end_mem_support⟩
  refine ⟨v.1,v.2,fun s => ?_⟩
  have same := roughArrayForest_ancestor_forces U ht root (g p) (g q) B h0 ∅ p q α x
    (fun y hy => (m y ⟨x,hx,hy⟩).1) (fun y hy => (m y ⟨x,hx,hy⟩).2)
  unfold RoughRootedForest.vertexAt
  rw [same]
  have flow {F G : ℝ → R3} (d : F = G) (hF : IntegrableOn F (Icc a b))
      (hG : IntegrableOn G (Icc a b)) (w : PhasePoint) :
      (B.flow h0 hF).atPhase w s = (B.flow h0 hG).atPhase w s := by
    subst G
    rfl
  exact flow v.2 _ _ _

end
end CoulombR12.Tree
