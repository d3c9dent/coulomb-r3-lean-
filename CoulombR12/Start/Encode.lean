import CoulombR12.Start.Stamps
import CoulombR12.Start.Premium

/-! Record a graph only after summing its stamps. Recovery includes
the vertex set, so that the one-vertex case is also injective. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Reduction Counting Start
namespace CoulombR12.Opening
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {n m k g : ℕ}
  {N M R C L A B t r u ζ δ ξ : ℝ} {w : Sym2 V → ℝ} {J : Finset (Sym2 V)}

def inRank (J : Finset (Sym2 V)) (g : ℕ) (X : Item G m) := stampedRank J X.1 = g

def graphs (G : SimpleGraph V) (J : Finset (Sym2 V)) (m g : ℕ) :=
  Pins.underlying (inRank (G:=G) (m:=m) J g)

theorem represented {H : G.Subgraph} (h : H ∈ graphs G J m g) :
    ∃ X : Item G m, stampedRank J X.1 = g ∧ X.1.sub = H :=
  (Pins.underlying_iff _ _).mp h

theorem code (w : Sym2 V → ℝ) (r : g ≤ k) {H : G.Subgraph} (h : H ∈ graphs G J m g) :
    ∃ p : Record V k, p.1 = H.verts ∧ recover p = H.edgeSet ∧
      mainEdges p = edges (kruskalForest w H) := by
  obtain ⟨X,z,rfl⟩ := represented h
  obtain ⟨l,t⟩ := record_exists w X J (z.trans_le r)
  refine ⟨⟨_,treeOf w X,l⟩,kruskalFold_verts ..,t,?_⟩
  let D := kruskalForest w X.1.sub
  change D.coe.edgeFinset.image (Sym2.map Subtype.val) = edges D
  ext e
  simp only [Finset.mem_image,SimpleGraph.mem_edgeFinset,edges,Set.Finite.mem_toFinset]
  exact Set.ext_iff.mp D.image_coe_edgeSet_coe e

theorem records (G : SimpleGraph V) (J : Finset (Sym2 V)) (m : ℕ)
    (w : Sym2 V → ℝ) (r : g ≤ k) :
    ∃ f : ↥(graphs G J m g) → Record V k, Injective f ∧
      ∀ H, mainEdges (f H) = edges (kruskalForest w H.val) := by
  choose f a b c using fun H : ↥(graphs G J m g) => code w r H.property
  refine ⟨f,?_,c⟩
  intro H K e
  have verts := (a H).symm.trans ((congrArg Sigma.fst e).trans (a K))
  have edge := (b H).symm.trans ((congrArg recover e).trans (b K))
  refine Subtype.ext (Subgraph.ext verts ?_)
  funext i j
  exact propext (show s(i,j) ∈ H.val.edgeSet ↔ s(i,j) ∈ K.val.edgeSet by rw [edge])
end
end CoulombR12.Opening
