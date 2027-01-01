import CoulombR12.CoreDetails.Root

/-! Ruling out a retained-root core by the small tree test and the enlargement rule with the original size budget. -/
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

/-- Use the reserve from the actual enlargement, then invoke maximality on
the lifted exterior. No prior bound on the size of the active core is used. -/
theorem excluded {F : Finset (Sym2 V)}
    (h : Exterior A D M o)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (core : Core left right (some (M.connectedComponentMk o)) K)
    (ready : Ready left right (some (M.connectedComponentMk o)) K i
      (fun e => priority M w e.val) lo hi)
    (wa : lo i = N^(-a)) (wb : hi i = N^b)
    (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (hu : b < 1)
    (hs : a < α) (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (ht : 0 < η) (hp : 0 < b₀) (bl : b₀ ≤ b)
    (fuse : ∀ e ∈ M.edgeSet, e ∉ A.edgeSet → N^b < w e)
    (hd : δ < 1) (tree : Small G N δ w (lim g k η)) (room : Sync.size g b ≤ k)
    (rank : graphNullity G < g) (stop : Stops F G N w g (lim g k η))
    (seed : Seed N w k I) (ended : Ended N η α b₀ w g k I A) :
    M.connectedComponentMk o ∉ active K := by
  intro root
  obtain ⟨x,hx,_⟩ := id link
  have ap := ha.trans hs
  obtain ⟨T,E,r,s,hr,he⟩ := Enlargement.invariant hn ap hp ht small stop seed ended.1
  obtain ⟨_,cost,_⟩ := size_cost s ap small seed.2.2.2 hr he
  have fit : A.edgeSet.ncard+Sync.size g b ≤ lim g k η := by
    have le := s.sz
    have inc := Nat.mul_le_mul_right (k+1) hr
    unfold Reduction.lim
    nlinarith
  have eq : (fun e : Live D M => priority M w e.val) = fun e => w e.val := by
    funext e
    simp [priority,e.property.2]
  rw [eq] at ready
  obtain ⟨_,rlt,inc,cj,_,count,bound,Y,few,low,high⟩ :=
    rooted h link hx root core ready wa wb hn ha hb hu (hs.trans small) fuse hd tree fit
      s.con s.pos cost.le rank
  exact no_root_core hn ap hs bl ended (show A ≤ extension h K x from le_sup_left)
    cj inc (by omega) low Y (few.trans (Nat.mul_le_mul_left _ rlt.le)) high

end
end CoulombR12.CoreDetails
