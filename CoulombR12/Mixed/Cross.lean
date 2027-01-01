import CoulombR12.Mixed.Centre
import CoulombR12.Passages.Scale

/-! Cross mass estimate (encounter:cross). The speed is common but
the heights and the integration sets can come from different histories. -/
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
variable {A B : ℝ}

structure Control (N Q C A : ℝ) (f : ℝ → ℝ) (J : Set ℝ) : Prop where
  nonneg : 0 ≤ A
  cubic : mass N f J ≤ C * A
  square : kick N f J ≤ C * Passages.radius N Q * Real.sqrt A
  sup : ∀ t ∈ J, (f t)⁻¹ ≤ Real.sqrt (N*Q*A)

theorem control_of_cap {T ℓ : ℝ} (H : LocalLaw N Q r s T ℓ c)
    (k2 : 2 * Passages.cost T ℓ c 2 ≤ C) (k3 : Passages.cost T ℓ c 3 ≤ C)
    (an : 0 ≤ A) (me : MeasurableSet J) (l : J ⊆ Icc 0 s)
    (h : ∀ t ∈ J, height N Q r t ≤ A) : Control N Q C A r J := by
  obtain ⟨m,b,z⟩ := H.cellmass an me l h
  exact ⟨an,m.trans (mul_le_mul_of_nonneg_right k3 an),b.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (by positivity))
      (Real.sqrt_nonneg _)),z⟩

theorem radial_product (hn : 0 < N) (hq : 0 < Q) (ha : 0 ≤ A) :
    Real.sqrt (N*Q*B) * (C * Passages.radius N Q * Real.sqrt A) = C * Real.sqrt (A*B) := by
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hn.le,Real.sqrt_mul ha]
  have n := Real.sqrt_pos_of_pos hn
  have q := Real.sqrt_pos_of_pos hq
  unfold Passages.radius
  field_simp

theorem cross (hn : 0 < N) (hk : 0 ≤ K) (hq : 0 < Q)
    (R : Regular s r) (G : Regular u q) (me : MeasurableSet J)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (f : Control N Q C A r J) (g : Control N Q C B q J)
    (win : ∀ t ∈ J, |t-τ| ≤ 1) :
    onSet K N r q J τ ≤ 2*K*C*Real.sqrt (A*B) := by
  have P := (integrable hn R l 2).const_mul (Real.sqrt (N*Q*B))
  have U := (integrable hn G m 2).const_mul (Real.sqrt (N*Q*A))
  calc
    _ ≤ K * (∫ t in J, (Real.sqrt (N*Q*B) * (N*r t^2)⁻¹ +
        Real.sqrt (N*Q*A) * (N*q t^2)⁻¹)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (moment_int hn R G l m _ _) ((P.add U).const_mul _) me ?_
      intro t ht
      have h₁ := R.pos t (l ht)
      have h₂ := G.pos t (m ht)
      refine (mul_le_of_le_one_left
        (show 0 ≤ secantKernel K N (r t) (q t) by unfold secantKernel; positivity) (win t ht)).trans ?_
      calc
        _ = K * ((q t)⁻¹ * (N*r t^2)⁻¹ + (r t)⁻¹ * (N*q t^2)⁻¹) := by
          unfold secantKernel
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (g.sup t ht) (by positivity))
          (mul_le_mul_of_nonneg_right (f.sup t ht) (by positivity))) hk
    _ ≤ K * (Real.sqrt (N*Q*B) * (C * Passages.radius N Q * Real.sqrt A) +
        Real.sqrt (N*Q*A) * (C * Passages.radius N Q * Real.sqrt B)) := by
      rw [integral_add P U,integral_const_mul,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left f.square (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left g.square (Real.sqrt_nonneg _))) hk
    _ = _ := by
      rw [radial_product hn hq f.nonneg,radial_product hn hq g.nonneg,mul_comm B A]
      ring

end Passages.Mixed
end
end CoulombR12
