import CoulombR12.CoreDetails.Retained

/-! The active core through a retained root satisfies the same sharp bound. Its entire exterior fits the next rank extension. -/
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

theorem rooted (h : Exterior A D M o)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) (hx : x ∈ K)
    (root : M.connectedComponentMk o ∈ active K)
    (core : Core left right (some (M.connectedComponentMk o)) K)
    (ready : Ready left right (some (M.connectedComponentMk o)) K i (fun e => w e.val) lo hi)
    (wa : lo i = N^(-a)) (wb : hi i = N^b)
    (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (hu : b < 1)
    (small : a < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (fuse : ∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^b < w e)
    (hd : δ < 1) (tree : Small G N δ w k) (room : A.edgeSet.ncard+Sync.size g b ≤ k)
    (ca : A.Connected) (pos : ∀ e ∈ A.edgeSet, 0 < w e) (neg : loss N w A ≤ 3/2)
    (rank : graphNullity G < g) :
    let J := extension h K x
    1 ≤ null K ∧ null K < g ∧ d A < d J ∧ J.Connected ∧
    (active K).card ≤ length b (null K) ∧
    (edges J \ edges A).card ≤ 2*length b (null K)+null K-1 ∧
    2*length b (null K)+null K+1 < Sync.size g b ∧
    few N a b w (edges J \ edges A) (null K) := by
  intro J
  obtain ⟨cj,_,inc⟩ := root_counts ca h link root x hx
  change J.Connected at cj
  change _ ≤ d J + _ at inc
  have sub : A ≤ J := le_sup_left
  have ab := Real.rpow_le_rpow_of_exponent_le hn.le (show -a ≤ b by linarith)
  obtain ⟨p,Z,c,low,high⟩ := root_weight h link hx root core ready wa wb ab fuse
  have dr : d J < g := by
    have z := (embed_rank cj).trans_lt ((Sync.rank_mono J.spanningCoe_le).trans_lt rank)
    unfold graphNullity at z
    rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr cj.coe,Nat.card_coe_set_eq] at z
    exact z
  have dp : d A+null K ≤ d J := by unfold null at p ⊢;omega
  have hr : null K < g := by omega
  have sz := space hr hb hu
  have v := vertices hn ha hb (slack hr ha small) ca cj sub pos neg c low high hd tree (by omega)
  have t := Set.ncard_sdiff_add_ncard_of_subset sub.1
  have av := root_blocks h link hx root
  change (active K).card ≤ (J.verts \ A.verts).ncard+1 at av
  have wv : (active K).card ≤ length b (null K) := by omega
  refine ⟨p,hr,by omega,cj,wv,?_,sz,Z,c,low,high⟩
  have q : (edges J \ edges A).card ≤ K.card+(J.verts \ A.verts).ncard := root_edges h x K
  have y : K.card+1 ≤ (active K).card+null K := by unfold null;omega
  omega

end
end CoulombR12.CoreDetails
