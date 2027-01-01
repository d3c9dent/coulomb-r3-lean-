import CoulombR12.ForestRules.Plain

/-! One forest certificate for the specified case, including the outer-quantile omission, interior and exterior orders, and the eight-edge alternative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForestRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G M : SimpleGraph V}
  {N b₀ b₁ α δ η T : ℝ} {g k : ℕ} {a b : ℕ → ℝ}
  {w : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {tag : Sym2 V → Prop}
  {I J : G.Subgraph} {L : List (Sym2 V)} {e : Sym2 V}
attribute [local irreducible] Sync.size
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable (p : Data G M w q tag N T δ g k a b α b₀ b₁)

local instance (priority := high) cutEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

/-- The full SeedResult record, with the size and all-mark statements for
the very same removal list, root assignment and restoration. -/
def Specified (G : SimpleGraph V) (A : G.Subgraph) (o : A.verts) (F : SimpleGraph V)
    (w : Sym2 V → ℝ) (a b γ : ℕ → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (g : ℕ) (p : Option (Sym2 A.verts)) (tag : Sym2 V → Prop) (b₁ : ℝ) :=
    let ε := fun n => N^(-(2*γ n))
    let M := F.deleteEdges A.edgeSet
    let I := F.comap (Subtype.val : A.verts → V)
    ∃ (X : List (Sym2 V)) (Y : List (Sym2 A.verts)) (P : List (Sym2 V)) (j : ℕ), j ≤ X.length ∧ ScheduledInternal A.coe I (w ∘ embedEdge A) a b j p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := trim G A.spanningCoe P
      let R := restoreBridges A.spanningCoe P ⊔ M
      let L := X ++ Z
      L.length < 2*g ∧ Kept G w q tag N b₁ γ g L (p.map (embedEdge A)) ∧
      (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic ∧
      (∃ S Q, firstPrune D R o.val S Q ∧
        Schedule D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j) ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      F ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T ∧
      let U := G.deleteEdges {e | e ∈ L}
      (∀ e ∈ X, Indexed G U w q a b ε 0 j e) ∧
      (∀ f ∈ Y, p ≠ some f → Indexed G U w q a b ε j (j+Y.length) (embedEdge A f)) ∧
      j + Y.length < 2*g ∧
      (∀ u v, u ∈ A.verts → v ∈ A.verts → ∀ t : U.Walk u v, t.IsPath →
        ∀ e ∈ t.edges, e ∈ A.edgeSet) ∧
      (∀ u v, G.Adj u v → ¬ (restoreBridges G L).Adj u v → s(u,v) ∉ A.edgeSet →
        ∀ path : (restoreBridges G L).Walk v u, path.IsPath →
          (∃ e ∈ path.edges, e ∈ A.edgeSet) → 8 ≤ (path.edges.toFinset \ edges A).card) ∧
      (∀ f, p = some f → embedEdge A f ∈ L ∧ embedEdge A f ∉ (restoreBridges G L).edgeSet) ∧
      (p = none → graphNullity A.coe = 1 →
        ∃ x : Live A.coe I, Y = [x.val] ∧ x.val ∈ cyclic A.coe ∧
          (∀ e ∈ cyclic A.coe, w (embedEdge A x.val) ≤ w (embedEdge A e)) ∧
          ∃ P K, Pruned left right none (Finset.univ : Finset (Live A.coe I)) K P ∧
            Core left right none K ∧ x ∈ K ∧
            ((∃ Q, Run left right none (fun e => w (embedEdge A e.val)) a b j K [x] Q ∅) ∨
            (Ready left right none K j (fun e => w (embedEdge A e.val)) a b ∧
             Chords K (K.erase x) (w ∘ embedEdge A) ∧ (liftGraph (K.erase x)).IsAcyclic))) ∧
      ∃ S Q W H, firstPrune D R o.val S Q ∧
        Journal D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j W H ∧
        ∃ (inner : A.verts → A.verts) (z : V → V),
          InsideTrace A.coe I (w ∘ embedEdge A) (q ∘ embedEdge A) N a b γ j p Y inner ∧
          BoundTrace D R (some (R.connectedComponentMk o.val)) (priority R w) a b
            (fun v => z (pick v)) (BatchSync G U q w N γ) 0 S X j W H ∧
          Assignment (A.coe.deleteEdges {e | e ∈ Y}) inner ∧
          Assignment U z ∧ (∀ x : A.verts, z x.val = (inner x).val) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ f x y, ((A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (inner y) x →
            (U.deleteEdges {embedEdge A f}).Reachable (z y.val) x.val

include p in
theorem Data.retain (o : J.verts) (r : Option (Sym2 J.verts))
    (off : ∀ i, r = some i → ¬tag (embedEdge J i))
    (z : SeedResult G J o M w (low N a) (high N b) a q N g r) :
    Specified G J o M w (low N a) (high N b) a q N g r tag b₁ := by
  obtain ⟨X,Y,P,j,h,s,rest⟩ := z
  refine ⟨X,Y,P,j,h,s,?_,?_,rest⟩
  · have u := rest.2.2.2.2.1
    have := p.rank
    change (X ++ Y.map (embedEdge J)).length < 2*g
    exact lt_of_le_of_lt u (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ex,inside,bound,_⟩ := rest
  refine p.kept (o:=r.map (embedEdge J)) ?_ ?_
  · intro e eq
    cases r with
    | none => contradiction
    | some f =>
      have m : embedEdge J f = e := Option.some.inj eq
      exact m ▸ off f rfl
  intro e he ne
  rcases List.mem_append.mp he with u|u
  · exact enlarge_index (ex e u) (by omega)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
  exact enlarge_index (inside i hi (by intro h; exact ne (by rw [h]; rfl))) bound.le

end
end CoulombR12.ForestRules
