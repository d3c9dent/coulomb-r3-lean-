import CoulombR12.Mixed.Balance

/-! A small inverse-cube tail permits centring at the isolated passage.
If the tail is too large, use the recent window of the second copy. -/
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

theorem recent_part (hN : 0 < N) (hK : 0 ≤ K) (hr : Regular s r) (hq : Regular s q)
    (hb : 0 < b) (hb1 : b ≤ 1) (cap : ∀ D, MeasurableSet D → D ⊆ Icc 0 s → mass N q D ≤ b⁻¹)
    (F : Diffuse N s z b r) {τ d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ b^2)
    (ht : ∀ t ∈ Icc 0 s, |t-τ| ≤ 2)
    (tail : mass N r (Icc 0 s \ {t | |t-τ| ≤ d}) ≤ b^5) :
    Repeat.cost K N s r q ≤ 12*K*b := by
  let W := {t : ℝ | |t-τ| ≤ d}
  have hw : MeasurableSet W := measurableSet_le (by fun_prop) measurable_const
  have hi := measurableSet_Icc (a := (0:ℝ)) (b := s)
  refine (window hN hK hr hq hd (pow_pos hb 2) (pow_le_one₀ hb.le hb1) ht).trans ?_
  calc
    _ ≤ d * (2*K * (b⁻¹ + b⁻¹)) + 2*(2*K*(((b^2)^2)⁻¹*b^5+b^2*b⁻¹)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (F.total _ (hi.inter hw) inter_subset_left)
          (cap _ (hi.inter hw) inter_subset_left)) (by positivity)) hd)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left tail (by positivity))
          (mul_le_mul_of_nonneg_left (cap _ (hi.diff hw) sdiff_subset) (by positivity)))
          (by positivity)) (by positivity))
    _ ≤ b^2 * (2*K * (b⁻¹ + b⁻¹)) + 2*(2*K*(((b^2)^2)⁻¹*b^5+b^2*b⁻¹)) := by gcongr
    _ = _ := by field_simp; ring


namespace History
variable (F : History N s c C r)
    (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (hC : 1 ≤ C)
    (l : v ≤ s) (V : Regular v q) (hz : 0 < z) (hz1 : z ≤ 1)
include hn hk hc hC l V hz hz1

theorem single (small : impulse N v q ≤ z^2*F.Q) (hb : 0 < b) (hb1 : b ≤ 1)
    (tail : C*F.D ≤ b^2*z) (mass' : b * mass N q (Icc 0 v) ≤ z) :
    Repeat.cost K N v r q ≤ (K/c*(C+1)+4*K)*z := by
  let J := Icc 0 v
  have a : J ⊆ Icc 0 s := Icc_subset_Icc_right l
  have me : MeasurableSet J := measurableSet_Icc
  have A := F.measurable
  have m : mass N q (J \ F.window) ≤ mass N q J :=
    setIntegral_mono_set (integrable hn V Subset.rfl 3)
      ((ae_restrict_iff' me).mpr (Eventually.of_forall fun t ht => by
        positivity [V.pos t ht])) sdiff_subset.eventuallySubset
  refine (cost_le hn hk (crop F.reg l) V F.τ).trans ?_
  rw [partition hn F.reg V l le_rfl A,add_mul]
  apply add_le_add
  · exact F.near_bound hn hk hc hC V (me.inter A) (inter_subset_left.trans a)
      inter_subset_left inter_subset_right hz hz1 (le_trans (kick_le hn V inter_subset_left) small)
  · have f := (F.away (me.diff A) (sdiff_subset.trans a) (fun _ ht => ht.2)).cubic
    exact balance hn hk F.reg V (me.diff A) (sdiff_subset.trans a) sdiff_subset
      (F.clock (sdiff_subset.trans a)) hb hb1 (f.trans tail)
      ((mul_le_mul_of_nonneg_left m hb.le).trans mass')

theorem alternative (small : impulse N v q ≤ z^2*F.Q)
    (h₀ : 0 < b₀) (h₁ : b₀ ≤ 1) (hb : 0 < b) (hbz : b ≤ z)
    (D : Diffuse N v z b q) (tail : C*F.D ≤ z)
    (price : b₀ * mass N q (Icc 0 v) ≤ z)
    (product : C^2 * (F.H * F.D) ≤ b⁻¹ * (b₀^2*z)) :
    Repeat.cost K N v r q ≤ max (K/c*(C+1)+4*K) (12*K) * z := by
  have p := (le_max_left (K/c*(C+1)+4*K) (12*K))
  rcases D.split with h|⟨τ,d,d₁,d₂,clock,out⟩
  · exact (F.single hn hk hc hC l V hz hz1 small zero_lt_one le_rfl
      (by simpa using tail) (by simpa using h)).trans (mul_le_mul_of_nonneg_right p hz.le)
  by_cases t : C*F.D ≤ b₀^2*z
  · exact (F.single hn hk hc hC l V hz hz1 small h₀ h₁ t price).trans
      (mul_le_mul_of_nonneg_right p hz.le)
  have g := lt_of_not_ge t
  have bnd : C * F.H ≤ b⁻¹ := by
    apply le_of_mul_le_mul_right _ (show 0 < C*F.D by exact lt_trans (by positivity) g)
    exact (show C*F.H*(C*F.D) = C^2*(F.H*F.D) by ring).le.trans
      (product.trans (mul_le_mul_of_nonneg_left g.le (by positivity)))
  refine Repeat.symm.le.trans ((recent_part hn hk V (crop F.reg l) hb (hbz.trans hz1)
    (fun E m h => (F.total m (h.trans (Icc_subset_Icc_right l))).cubic.trans bnd)
    D d₁ d₂ clock out).trans ?_)
  exact mul_le_mul (le_max_right ..) hbz hb.le (by positivity)

end History
end Passages.Mixed
end
end CoulombR12
