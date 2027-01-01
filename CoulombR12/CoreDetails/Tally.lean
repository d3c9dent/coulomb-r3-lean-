import CoulombR12.CoreDetails.Free

/-! Count lifted matching edges once, with the two endpoints inside a single contracted block. -/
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

/-- Each lifted edge either comes from a live edge, or has a unique partner
at the first endpoint in the matching on the vertices outside the root. -/
lemma tally (sub : M ≤ D)
    (live : ∀ e ∈ Y, e ∈ (liftedComponent sub K (ends x.val).1).edgeSet)
    (P : Set V) (side : ∀ e ∈ Y, e ∈ M.edgeSet → (ends e).1 ∈ P)
    (pair : ∀ u ∈ P, ∀ v t, M.Adj u v → M.Adj u t → v = t) :
    Y.card ≤ K.card + P.ncard := by
  let B := K.image (fun f => f.val)
  let S := Y \ B
  have adj (e) (m : e ∈ S) : M.Adj (ends e).1 (ends e).2 := by
    have h : (liftedComponent sub K (ends x.val).1).Adj (ends e).1 (ends e).2 := by
      rw [← Subgraph.mem_edgeSet,ends_eq]
      exact live e (Finset.mem_sdiff.mp m).1
    have t : (liftGraph K).Adj (ends e).1 (ends e).2 := h.2.2
    rw [liftGraph,sup_adj,fromEdgeSet_adj,ends_eq] at t
    rcases t with a|⟨⟨f,n,j⟩,_⟩
    · exact a
    exact ((Finset.mem_sdiff.mp m).2 (Finset.mem_image.mpr ⟨f,n,j⟩)).elim
  have mem : ∀ e ∈ (↑S : Set (Sym2 V)), (ends e).1 ∈ P := by
    intro e m
    apply side e (Finset.mem_sdiff.mp m).1
    have h : s((ends e).1,(ends e).2) ∈ M.edgeSet := by rw [mem_edgeSet];exact adj e m
    rwa [ends_eq] at h
  have inj : Set.InjOn (fun e => (ends e).1) (↑S : Set (Sym2 V)) := by
    intro e me f mf eq
    change (ends e).1 = (ends f).1 at eq
    have v := pair _ (mem e me) _ _ (adj e me) (eq.symm ▸ adj f mf)
    exact (ends_eq e).symm.trans ((congrArg (fun z : V × V => s(z.1,z.2))
      (Prod.ext eq v)).trans (ends_eq f))
  have z := Set.ncard_le_ncard_of_injOn _ mem inj
  rw [Set.ncard_coe_finset] at z
  have cover : Y ⊆ B ∪ S := fun e he => by
    by_cases m : e ∈ B
    · exact Finset.mem_union_left _ m
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,m⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le z))

theorem lifted (sub : M ≤ D) (mt : LocalPairs K)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f) (hx : x ∈ K)
    (v : (active K).card ≤ length b (null K))
    (size : (liftedComponent sub K (ends x.val).1).verts.ncard ≤ length b (null K)) :
    let J := liftedComponent sub K (ends x.val).1
    J.edgeSet.ncard ≤ 2*length b (null K)+null K-1 := by
  intro J
  have z : J.edgeSet.ncard ≤ K.card+length b (null K) := by
    change J.verts.ncard ≤ _ at size
    have y := tally (x:=x) (Y:=edges J) sub (fun _ h => (Set.Finite.mem_toFinset _).mp h)
      J.verts (fun e he _ => J.edge_vert (show J.Adj (ends e).1 (ends e).2 by
        rw [← Subgraph.mem_edgeSet,ends_eq];exact (Set.Finite.mem_toFinset _).mp he))
      (fun u m v t => mt.2 _ _ _ ((active_lift sub link hx _).mp m))
    rw [card_edges] at y
    omega
  unfold null at v z ⊢
  omega

end
end CoulombR12.CoreDetails
