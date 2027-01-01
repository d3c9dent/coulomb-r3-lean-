import CoulombR12.Mixed.History

/-! One copy with a small opposing impulse and estimates obtained by
balancing the two inverse-cube masses. -/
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

theorem crop (R : Regular s r) (l : v ≤ s) : Regular v r :=
  ⟨R.cont.mono (Icc_subset_Icc_right l),fun t ht => R.pos t (Icc_subset_Icc_right l ht)⟩

theorem partition (hn : 0 < N) (R : Regular s r) (G : Regular u q)
    (l : v ≤ s) (m : v ≤ u) (me : MeasurableSet W) (K τ : ℝ) :
    moment K N v r q τ =
    onSet K N r q (Icc 0 v ∩ W) τ + onSet K N r q (Icc 0 v \ W) τ :=
  (integral_inter_add_sdiff me
    (moment_int hn R G (Icc_subset_Icc_right l) (Icc_subset_Icc_right m) K τ)).symm

theorem balance (hn : 0 < N) (hk : 0 ≤ K) (R : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (win : ∀ t ∈ J, |t-τ| ≤ 1) (p : 0 < b) (o : b ≤ 1)
    (x₁ : mass N r J ≤ b^2*z) (x₂ : b * mass N q J ≤ z) :
    onSet K N r q J τ ≤ 4*K*z := by
  have a : J ⊆ Icc 0 (min s u) := fun t ht => ⟨(l ht).1,le_min (l ht).2 (m ht).2⟩
  have h := part hn hk (crop R (min_le_left ..)) (crop G (min_le_right ..))
    me a zero_le_one win p o
  rw [one_mul] at h
  refine h.trans ?_
  have j : (b^2)⁻¹*mass N r J ≤ z := (inv_mul_le_iff₀ (by positivity)).mpr x₁
  exact (mul_le_mul_of_nonneg_left (add_le_add j x₂) (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

namespace History
variable (F : History N s c C r) (G : History N u c C q)

theorem near_bound (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (hC : 1 ≤ C)
    (V : Regular u q) (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (w : J ⊆ F.window) (hz : 0 < z) (hz1 : z ≤ 1)
    (small : kick N q J ≤ z^2*F.Q) :
    onSet K N r q J F.τ ≤ K/c*(C+1)*z := by
  have cp := zero_lt_one.trans_le hC
  have qp := F.speed
  have i : kick N r J ≤ C * C * F.Q :=
    (kick_le hn F.reg l).trans (F.bound.trans (by gcongr; exact F.cap))
  have j : Real.sqrt (kick N r J * kick N q J) ≤ C*z*F.Q :=
    Real.sqrt_le_iff.mpr ⟨by positivity,(mul_le_mul i small (kick_nonneg hn q J)
      (by positivity)).trans_eq (by ring)⟩
  have y := small.trans (mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith) qp.le)
  refine (local_one hn hk F.reg V me l m hc qp (fun t ht =>
    F.near t (l ht) ((show |t-F.τ| ≤ F.lag from w ht).trans
      (by linarith [F.gap])))).trans ?_
  rw [div_le_iff₀ qp]
  exact (mul_le_mul_of_nonneg_left (add_le_add j y) (div_nonneg hk hc.le)).trans_eq (by ring)

end History
end Passages.Mixed
end
end CoulombR12
