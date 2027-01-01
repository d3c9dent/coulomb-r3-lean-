import CoulombR12.Mixed.Balance

/-! If the centres are far apart, a single small cross product suffices.
No distributional estimate is used in the choice of centre. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {z b₀ H D A B d ℓ x y : ℝ} {W : Set ℝ}

namespace History
variable (F : History N s c C r) (G : History N u c C q)
    (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (hC : 1 ≤ C) (l : v ≤ s) (m : v ≤ u)

def factor (K c C : ℝ) := K/c*(C+1) + 2*K*C

include hn hk hc hC l m

theorem separated (same : F.Q = G.Q) (lag : F.lag = G.lag)
    (gap : 2*F.lag < |F.τ-G.τ|) (hz : 0 < z) (hz1 : z ≤ 1)
    (small : C * Passages.radius N G.Q * Real.sqrt G.D ≤ z^2*G.Q)
    (prod : F.D * G.H ≤ z^2) :
    Repeat.cost K N v r q ≤ factor K c C * z := by
  let J := Icc 0 v
  have a : J ⊆ Icc 0 s := Icc_subset_Icc_right l
  have b : J ⊆ Icc 0 u := Icc_subset_Icc_right m
  have me : MeasurableSet J := measurableSet_Icc
  have A := F.measurable
  refine (cost_le hn hk (crop F.reg l) (crop G.reg m) F.τ).trans ?_
  rw [partition hn F.reg G.reg l m A, factor,add_mul]
  apply add_le_add
  · have e := (G.away (me.inter A) (inter_subset_left.trans b)
      (inter_subset_right.trans (F.disjoint G lag gap))).square
    rw [← same] at small e
    exact F.near_bound hn hk hc hC G.reg (me.inter A) (inter_subset_left.trans a)
      (inter_subset_left.trans b) inter_subset_right hz hz1 (e.trans small)
  · have f := F.away (me.diff A) (sdiff_subset.trans a) (fun _ ht => ht.2)
    have g := G.total (me.diff A) (sdiff_subset.trans b)
    rw [← same] at g
    have cp := zero_lt_one.trans_le hC
    exact (cross hn hk F.speed F.reg G.reg (me.diff A) (sdiff_subset.trans a)
      (sdiff_subset.trans b) f g (F.clock (sdiff_subset.trans a))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hz.le,prod⟩) (by positivity))

theorem either_side (same : F.Q = G.Q) (lag : F.lag = G.lag)
    (gap : 2*F.lag < |F.τ-G.τ|) (hz : 0 < z) (hz1 : z ≤ 1)
    (small : C * Passages.radius N F.Q * Real.sqrt F.D ≤ z^2*F.Q)
    (small' : C * Passages.radius N G.Q * Real.sqrt G.D ≤ z^2*G.Q)
    (prod : min (F.D*G.H) (G.D*F.H) ≤ z^2) :
    Repeat.cost K N v r q ≤ factor K c C * z := by
  rcases min_le_iff.mp prod with p|p
  · exact F.separated G hn hk hc hC l m same lag gap hz hz1 small' p
  · rw [Repeat.symm]
    exact G.separated F hn hk hc hC m l same.symm lag.symm
      (by rw [← lag, abs_sub_comm]; exact gap) hz hz1 small p

end History
end Passages.Mixed
end
end CoulombR12
