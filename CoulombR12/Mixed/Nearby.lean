import CoulombR12.Mixed.Balance

/-! The two physical centres need not agree. For close centres, their
main intervals can both be enlarged to the union before estimating the
moments. This makes the choice of the better centre valid on both parts. -/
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

include hn hk l m

theorem two_parts (me : MeasurableSet W)
    (a₁ : min (onSet K N r q (Icc 0 v ∩ W) F.τ) (onSet K N r q (Icc 0 v ∩ W) G.τ) ≤ A)
    (b₁ : onSet K N r q (Icc 0 v \ W) F.τ ≤ B)
    (b₂ : onSet K N r q (Icc 0 v \ W) G.τ ≤ B) :
    Repeat.cost K N v r q ≤ A+B := by
  have h (t : ℝ) := (cost_le hn hk (crop F.reg l) (crop G.reg m) t).trans_eq
    (partition hn F.reg G.reg l m me K t)
  rcases min_le_iff.mp a₁ with p|p
  · exact (h F.τ).trans (add_le_add p b₁)
  · exact (h G.τ).trans (add_le_add p b₂)

include hc hC

theorem nearby (lag : F.lag = G.lag) (gap : |F.τ-G.τ| ≤ 2*F.lag)
    (f : C * F.D ≤ z) (g : C * G.D ≤ z) :
    Repeat.cost K N v r q ≤
      2*(K/c)*C^(2:ℝ)*(min F.θ G.θ)^(1/4:ℝ) + 4*K*z := by
  let W := F.window ∪ G.window
  let J := Icc 0 v
  have a : J ⊆ Icc 0 s := Icc_subset_Icc_right l
  have b : J ⊆ Icc 0 u := Icc_subset_Icc_right m
  have me : MeasurableSet J := measurableSet_Icc
  have w : MeasurableSet W := F.measurable.union G.measurable
  have out (t : ℝ) (t₁ : ∀ x ∈ J \ W, |x-t| ≤ 1) :
      onSet K N r q (J \ W) t ≤ 4*K*z := by
    have x := (F.away (me.diff w) (sdiff_subset.trans a)
      (fun _ h => fun e => h.2 (Or.inl e))).cubic
    have y := (G.away (me.diff w) (sdiff_subset.trans b)
      (fun _ h => fun e => h.2 (Or.inr e))).cubic
    exact balance hn hk F.reg G.reg (me.diff w) (sdiff_subset.trans a) (sdiff_subset.trans b)
      t₁ zero_lt_one le_rfl (by simpa using x.trans f) (by simpa using y.trans g)
  refine F.two_parts G hn hk l m w ?_ (out _ (F.clock (sdiff_subset.trans a)))
    (out _ (G.clock (sdiff_subset.trans b)))
  have near := F.joint G lag gap
  have near' := G.joint F lag.symm (by rw [abs_sub_comm,← lag]; exact gap)
  rw [swap K N r q _ G.τ]
  exact lemma_2_3_mixedpulse_both_isolated (div_nonneg hk hc.le) hC F.speed G.speed
    (impulse_nn hn F.reg) (impulse_nn hn G.reg) F.nonneg G.nonneg F.bound G.bound F.cap G.cap
    (Mixed.one hn hk F.reg G.reg (me.inter w) (inter_subset_left.trans a)
      (inter_subset_left.trans b) hc F.speed (fun t h => F.near t (a h.1) (near t h.2)))
    (Mixed.one hn hk G.reg F.reg (me.inter w) (inter_subset_left.trans b)
      (inter_subset_left.trans a) hc G.speed (fun t h => G.near t (b h.1) (near' t (Or.symm h.2))))

end History
end Passages.Mixed
end
end CoulombR12
