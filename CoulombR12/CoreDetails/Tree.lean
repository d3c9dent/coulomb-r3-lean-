import CoulombR12.CoreDetails.Extend
import CoulombR12.CoreDetails.Gain

/-! A connected lift with too many vertices produces a forbidden small tree. This also covers an expanded root. -/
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

/-- If there are enough outside vertices, grow a tree of the required size.
The two strict product inequalities hold for this very tree. -/
theorem witness (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (small : 6*r*a < 1/2)
    (ca : A.Connected) (cj : J.Connected) (sub : A ≤ J) (p : ∀ e ∈ A.edgeSet, 0 < w e)
    (neg : loss N w A ≤ 3/2) (few : X.card ≤ 6*r)
    (low : ∀ e ∈ edges J \ edges A, N^(-a) < w e)
    (high : ∀ e ∈ edges J \ edges A, e ∉ X → N^b < w e)
    (many : A.verts.ncard+length b r ≤ J.verts.ncard) :
    ∃ U : G.Subgraph, U ≤ J ∧ U.coe.IsTree ∧ U.edgeSet.ncard ≤ A.edgeSet.ncard+length b r ∧
      N^(2:ℝ) < N^(power a b r) ∧ N^(power a b r) < ∏ e ∈ edges U, w e := by
  obtain ⟨o,ho⟩ := ca.nonempty
  obtain ⟨T,_,ta,tv,tr⟩ := extend (inferInstance : Finite V) ca (singleton_tree o) (by simpa using ho)
  obtain ⟨U,tu,uj,ut,s,k⟩ := extend_exact cj sub tr ta tv many
  have q := fresh hn ha hb s few (fun e he => low e (k he)) (fun e he => high e (k he))
  have np := one_pos.trans hn
  refine ⟨U,uj,ut,?_,Real.rpow_lt_rpow_of_exponent_lt hn (exponent hb small),?_⟩
  · have ct := Set.ncard_le_ncard (Subgraph.edgeSet_mono ta)
    rw [Finset.card_sdiff_of_subset (mono_edges tu),card_edges,card_edges] at s
    omega
  · rw [←Finset.prod_sdiff (mono_edges tu)]
    have l := initial hn p neg ta
    have t := mul_lt_mul_of_pos_right q (Real.rpow_pos_of_pos np (-(3/2:ℝ)))
    rw [←Real.rpow_add np,add_neg_cancel_right] at t
    exact t.trans_le (mul_le_mul_of_nonneg_left l (Real.rpow_pos_of_pos np _ |>.trans q).le)

def Small (G : SimpleGraph V) (N δ : ℝ) (w : Sym2 V → ℝ) (k : ℕ) :=
  ∀ U : G.Subgraph, U.Connected → U.coe.IsAcyclic → U.edgeSet.ncard ≤ k →
    ∏ e ∈ edges U, w e ≤ N^(1+δ)

theorem vertices (hn : 1 < N) (ha : 0 < a) (hb : 0 < b) (small : 6*r*a < 1/2)
    (ca : A.Connected) (cj : J.Connected) (sub : A ≤ J) (p : ∀ e ∈ A.edgeSet, 0 < w e)
    (neg : loss N w A ≤ 3/2) (few : X.card ≤ 6*r)
    (low : ∀ e ∈ edges J \ edges A, N^(-a) < w e)
    (high : ∀ e ∈ edges J \ edges A, e ∉ X → N^b < w e)
    (hd : δ < 1) (tree : Small G N δ w k) (room : A.edgeSet.ncard+length b r ≤ k) :
    J.verts.ncard < A.verts.ncard+length b r := by
  by_contra! many
  obtain ⟨U,_,tr,sz,u,v⟩ := witness hn ha hb small ca cj sub p neg few low high many
  have bound := tree U (Subgraph.connected_iff'.mpr tr.connected) tr.isAcyclic (sz.trans room)
  exact (u.trans v).not_ge (bound.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)))

end
end CoulombR12.CoreDetails
