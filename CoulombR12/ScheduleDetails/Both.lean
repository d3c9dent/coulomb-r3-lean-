import CoulombR12.ScheduleDetails.Root

/-! The stronger batch property holds for the same deletion lists, sizes, roots and restored trees in both cases of the reduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ScheduleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
open MaximalForest
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {D M G U : SimpleGraph V}
  {w v : Sym2 V → ℝ} {q : Sym2 V → ℝ → ℝ} {N : ℝ} {a b γ : ℕ → ℝ}
  {B T : Finset (Live D M)} {i j : ℕ} {o : Option M.ConnectedComponent}
  {z : M.ConnectedComponent → V} {S K : Finset (Live D M)}
  {L : List (Sym2 V)} {Q : List (M.ConnectedComponent × Live D M)}
attribute [local instance high] bindEq

open ForestRules
variable {g k : ℕ} {α b₀ b₁ δ : ℝ} {tag : Sym2 V → Prop}
attribute [local irreducible] Sync.size
set_option maxRecDepth 4096

def OrdinaryForest (G M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (tag : Sym2 V → Prop) (N b₁ : ℝ) (a b : ℕ → ℝ) (g : ℕ) :=
  ∃ L : List (Sym2 V), L.Nodup ∧ L.length < 2*g ∧
    M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
    (restoreBridges G L).IsTree ∧ Kept G w q tag N b₁ a g L none ∧
    ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
      Recorded G M w q N (low N a) (high N b) a 0 L z

theorem unrooted (mono : ∀ f, Monotone (q f))
    (h : Plain G M w q tag N b₁ a b g) : OrdinaryForest G M w q tag N b₁ a b g := by
  obtain ⟨L,nd,len,m,ac,t,k,ρ,ass,r⟩ := h
  exact ⟨L,nd,len,m,ac,t,k,ρ,ass,record mono r⟩

def WithSeed (G : SimpleGraph V) (A : G.Subgraph) (o : A.verts) (F : SimpleGraph V)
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
          InteriorSteps A.coe I (w ∘ embedEdge A) (q ∘ embedEdge A) N a b γ j p Y inner ∧
          BoundTrace D R (some (R.connectedComponentMk o.val)) (priority R w) a b
            (fun v => z (pick v)) (Verified G U q w N γ) 0 S X j W H ∧
          Assignment (A.coe.deleteEdges {e | e ∈ Y}) inner ∧
          Assignment U z ∧ (∀ x : A.verts, z x.val = (inner x).val) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ f x y, ((A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (inner y) x →
            (U.deleteEdges {embedEdge A f}).Reachable (z y.val) x.val

theorem seeded {A : G.Subgraph} {origin : A.verts} {P₀ : Option (Sym2 A.verts)}
    (mono : ∀ f, Monotone (q f))
    (h : Specified G A origin M w a b γ q N g P₀ tag b₁) :
    WithSeed G A origin M w a b γ q N g P₀ tag b₁ := by
  obtain ⟨X,Y,P,j,start,sched,len,keep,ac,out,away,nd,num,mem,kept,ac',tree,
    eq,ix,iy,last,stay,eight,removed,rank,S₀,Q₀,W,H,pr,log,u,ρ,
    inner,outer,tail⟩ := h
  exact ⟨X,Y,P,j,start,sched,len,keep,ac,out,away,nd,num,mem,kept,ac',tree,
    eq,ix,iy,last,stay,eight,removed,rank,S₀,Q₀,W,H,pr,log,u,ρ,
    inside (fun _ => mono _) inner,exterior mono outer,tail⟩

end
end CoulombR12.ScheduleDetails
