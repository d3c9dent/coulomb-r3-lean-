import CoulombR12.CoreDetails.Degree

/-! Lift the failure of the first two deletion rules back onto original edges with at most 6d exceptions. -/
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

lemma split_edge (sub : M ≤ D)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (hx : x ∈ K) (e : Sym2 V)
    (he : e ∈ (liftedComponent sub K (ends x.val).1).edgeSet) :
    (∃ u v, M.connectedComponentMk u ∈ active K ∧ M.Adj u v ∧ s(u,v) = e) ∨
    ∃ f : K, f.val.val = e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have adj : (liftedComponent sub K (ends x.val).1).Adj u v := he
    have e' := (active_lift sub link hx u).mp ((liftedComponent sub K (ends x.val).1).edge_vert adj)
    have f : (liftGraph K).Adj u v := adj.2.2
    rw [liftGraph,sup_adj,fromEdgeSet_adj] at f
    rcases f with a|⟨⟨f,m,t⟩,_⟩
    · exact .inl ⟨u,v,e',a,rfl⟩
    exact .inr ⟨⟨f,m⟩,t⟩

def few (N a b : ℝ) (w : Sym2 V → ℝ) (Y : Finset (Sym2 V)) (r : ℕ) :=
  ∃ X : Finset (Sym2 V), X.card ≤ 6*r ∧
    (∀ e ∈ Y, N^(-a) < w e) ∧ ∀ e ∈ Y, e ∉ X → N^b < w e

theorem weights (sub : M ≤ D) (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (hx : x ∈ K) (eq : base.map Subtype.val = root) (core : Core left right root K)
    (ne : ∀ f : K, root ≠ some (left f.val) → root ≠ some (right f.val) →
      left f.val ≠ right f.val)
    (ready : Ready left right root K i (fun e => w e.val) lo hi)
    (wa : lo i = N^(-a)) (wb : hi i = N^b) (ab : N^(-a) ≤ N^b)
    (live : ∀ e ∈ Y, e ∈ (liftedComponent sub K (ends x.val).1).edgeSet)
    (fuse : ∀ u v, M.connectedComponentMk u ∈ active K → M.Adj u v →
      s(u,v) ∈ Y → N^b < w s(u,v)) :
    1 ≤ null K ∧ few N a b w Y (null K) := by
  obtain ⟨p,bound⟩ := cost eq core
  let B := exceptional (al (K:=K)) ar base
  refine ⟨p,B.image (fun f => f.val.val),Finset.card_image_le.trans bound,?_,?_⟩
  · intro e me
    rcases split_edge sub link hx _ (live e me) with ⟨u,v,m,h,rfl⟩|⟨f,rfl⟩
    · exact ab.trans_lt (fuse u v m h me)
    · rw [←wa];exact ready.1 f.val f.property
  · intro e me out
    rcases split_edge sub link hx _ (live e me) with ⟨u,v,m,h,rfl⟩|⟨f,rfl⟩
    · exact fuse u v m h me
    have ok : good (al (K:=K)) ar base (al f) ∧ good (al (K:=K)) ar base (ar f) := by
      by_contra bad
      exact out (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩,rfl⟩)
    have l := other eq _ ok.1.1
    have r := other eq _ ok.2.1
    rw [←wb]
    exact ready.2 f.val ⟨f.property,ne f l r,(active_deg (al f)).symm.trans ok.1.2,
      (active_deg (ar f)).symm.trans ok.2.2,l,r⟩

end
end CoulombR12.CoreDetails
