import CoulombR12.CoreDetails.Tally

/-! Expand the retained root. Count and price only the edges outside its subgraph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoreDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Reduction Reduction.Blocks
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X Y : Finset (Sym2 V)}
    {A J T : G.Subgraph} {w : Sym2 V → ℝ} {N α a b δ : ℝ} {g k m r : ℕ}
attribute [local irreducible] Sync.size

variable {D M : SimpleGraph V}
attribute [local instance high] liveEq
variable {K : Finset (Live D M)} {i : ℕ} {lo hi : ℕ → ℝ}
    {root : Option M.ConnectedComponent} {base : Option (active K)}
    {x : Live D M}
variable {o : V} {b₀ η : ℝ} {I : G.Subgraph}

theorem root_blocks (h : Exterior A D M o)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) (hx : x ∈ K)
    (root : M.connectedComponentMk o ∈ active K) :
    (active K).card ≤ ((extension h K x).verts \ A.verts).ncard + 1 := by
  let z := M.connectedComponentMk o
  have s : pick '' (↑((active K).erase z) : Set M.ConnectedComponent) ⊆
      (extension h K x).verts \ A.verts := by
    rintro _ ⟨v,m,rfl⟩
    obtain ⟨n,u⟩ := Finset.mem_erase.mp m
    exact ⟨Or.inr ((active_lift h.2.1 link hx _).mpr (by rw [pick_eq];exact u)),
      fun a => n ((pick_eq v).symm.trans ((h.2.2.1 _).mpr a))⟩
  have t := Set.ncard_le_ncard s
  rw [Set.ncard_image_of_injective _ (show Function.Injective (pick (M:=M)) from
    Function.LeftInverse.injective pick_eq),Set.ncard_coe_finset] at t
  exact (Finset.card_erase_add_one root).symm.le.trans (Nat.add_le_add_right t _)

lemma external (h : Exterior A D M o) (x : Live D M) (K : Finset (Live D M)) :
    ∀ e ∈ edges (extension h K x) \ edges A, e ∈ (liftedComponent h.2.1 K (ends x.val).1).edgeSet := by
  intro e he
  simp only [edges,Finset.mem_sdiff,Set.Finite.mem_toFinset] at he
  induction e using Sym2.inductionOn with
  | _ u v => exact (show (extension h K x).Adj u v from he.1).resolve_left he.2

lemma root_edges (h : Exterior A D M o) (x : Live D M) (K : Finset (Live D M)) :
    (edges (extension h K x) \ edges A).card ≤ K.card + ((extension h K x).verts \ A.verts).ncard := by
  let J := extension h K x
  refine tally h.2.1 (external h x K) _ ?_ (fun u hu v t => h.2.2.2.2.2.1 _ _ _ hu.2)
  intro e he m
  have adj : J.Adj (ends e).1 (ends e).2 := by
    rw [←Subgraph.mem_edgeSet,ends_eq]
    exact (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp he).1
  have z : M.Adj (ends e).1 (ends e).2 := by rw [←mem_edgeSet,ends_eq];exact m
  refine ⟨J.edge_vert adj,fun ha => (Finset.mem_sdiff.mp he).2 ?_⟩
  apply (Set.Finite.mem_toFinset _).mpr
  have q := Subgraph.mem_edgeSet.mpr (h.2.2.2.2.2.2 _ _ z ha)
  rwa [ends_eq] at q

lemma root_weight (h : Exterior A D M o)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) (hx : x ∈ K)
    (root : M.connectedComponentMk o ∈ active K)
    (core : Core left right (some (M.connectedComponentMk o)) K)
    (ready : Ready left right (some (M.connectedComponentMk o)) K i (fun e => w e.val) lo hi)
    (wa : lo i = N^(-a)) (wb : hi i = N^b) (ab : N^(-a) ≤ N^b)
    (fuse : ∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^b < w e) :
    1 ≤ null K ∧ few N a b w (edges (extension h K x) \ edges A) (null K) := by
  refine weights (base:=some ⟨_,root⟩) h.2.1 link hx rfl core ?_ ready wa wb ab
    (external h x K) (fun u v _ e m => fuse s(u,v) e (fun z =>
      (Finset.mem_sdiff.mp m).2 ((Set.Finite.mem_toFinset _).mpr z)))
  intro e l r z
  have al' : (ends e.val.val).1 ∉ A.verts := fun m => l (congrArg some ((h.2.2.1 _).mpr m).symm)
  have ar' : (ends e.val.val).2 ∉ A.verts := fun m => r (congrArg some ((h.2.2.1 _).mpr m).symm)
  rcases h.2.2.2.2.1 _ _ al' ar' (ConnectedComponent.exact z) with t|t
  · have f : D.Adj (ends e.val.val).1 (ends e.val.val).2 := by
      rw [←mem_edgeSet,ends_eq];exact e.val.property.1
    exact f.ne t
  exact e.val.property.2 (by rw [←ends_eq e.val.val];exact t)

end
end CoulombR12.CoreDetails
