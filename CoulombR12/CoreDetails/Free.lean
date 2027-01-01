import CoulombR12.CoreDetails.Tree
import CoulombR12.CoreDetails.Weights

/-! The sharp active-block bound for unrooted cores, including detached components and parallel edges. -/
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

theorem at_point (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (small : 6*r*a < 1/2)
    (cj : J.Connected) (cost : few N a b w (edges J) r)
    (hd : δ < 1) (tree : Small G N δ w k) (room : length b r ≤ k) :
    J.verts.ncard ≤ length b r := by
  obtain ⟨x,hx⟩ := cj.nonempty
  obtain ⟨Z,count,lo,hi⟩ := cost
  have le : G.singletonSubgraph x ≤ J := by simpa using hx
  have q := vertices hn ha hb small Subgraph.singletonSubgraph_connected cj le
    (by simp) (by simp [loss,edges];norm_num) count
    (fun e he => lo e (Finset.mem_sdiff.mp he).1) (fun e he => hi e (Finset.mem_sdiff.mp he).1)
    hd tree (by simpa using room)
  simp at q
  omega

theorem active_card (sub : M ≤ D) (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (hx : x ∈ K) : (active K).card ≤ (liftedComponent sub K (ends x.val).1).verts.ncard := by
  have h : pick '' (↑(active K) : Set M.ConnectedComponent) ⊆
      (liftedComponent sub K (ends x.val).1).verts := by
    rintro _ ⟨v,hv,rfl⟩
    exact (active_lift sub link hx _).mpr (by rw [pick_eq]; exact hv)
  have t := Set.ncard_le_ncard h
  rwa [Set.ncard_image_of_injective _ (show Function.Injective (pick (M:=M)) from
    Function.LeftInverse.injective pick_eq),Set.ncard_coe_finset] at t

theorem unrooted (sub : M ≤ D) (mt : LocalPairs K)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (hx : x ∈ K) (core : Core left right none K)
    (ready : Ready left right none K i (fun e => w e.val) lo hi)
    (wa : lo i = N^(-a)) (wb : hi i = N^b)
    (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (hu : b < 1)
    (small : a < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (fuse : ∀ u v, M.connectedComponentMk u ∈ active K → M.Adj u v → N^b < w s(u,v))
    (hd : δ < 1) (tree : Small D N δ w k) (room : Sync.size g b ≤ k)
    (rank : graphNullity D < g) :
    1 ≤ null K ∧ null K < g ∧ (active K).card ≤ length b (null K) ∧
      (liftedComponent sub K (ends x.val).1).verts.ncard ≤ length b (null K) ∧
      2*length b (null K)+null K+1 < Sync.size g b := by
  let J := liftedComponent sub K (ends x.val).1
  have con : J.Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have ra := (embed_rank con).trans_lt ((Sync.rank_mono J.spanningCoe_le).trans_lt rank)
  obtain ⟨_,q⟩ := local_counts sub mt link hx
  change _ ≤ _ + graphNullity J.coe at q
  have hr : null K < g := by unfold null;omega
  have ab := Real.rpow_le_rpow_of_exponent_le hn.le (show -a ≤ b by linarith)
  obtain ⟨p,cost⟩ := weights (Y:=edges J) (base:=none) sub link hx rfl core
    (fun e _ _ => local_ne mt e) ready wa wb ab (fun _ he => (Set.Finite.mem_toFinset _).mp he)
    (fun u v h e _ => fuse u v h e)
  have sz := space hr hb hu
  have z := at_point hn ha hb (slack hr ha small) con cost hd tree (by omega)
  exact ⟨p,hr,(active_card sub link hx).trans z,z,sz⟩

end
end CoulombR12.CoreDetails
