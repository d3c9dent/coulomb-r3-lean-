import CoulombR12.SingularTimes.Leg

/-! The cross inner product at two times is estimated before choosing the length scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

lemma Leg.exchange (h : Leg B V a b c C L) (ht : t ∈ Icc a b)
    (hx : Small (B t) r x) (e : ‖y‖ = 1) :
    |⟪V t x,B t y⟫| = |⟪B t x,V t y⟫| ∧ |⟪B t x,V t y⟫| ≤ C*r := by
  exact ⟨congrArg abs (h.sym t ht x y).symm,(abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hx.2 (h.unit ht e) (norm_nonneg _) ((norm_nonneg _).trans hx.2)).trans_eq
      (mul_comm ..))⟩

lemma Leg.cross (h : Leg B V a b c C L) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hx : Small (B t) r x) (hy : Small (B s) r y) :
    |t-s| * |⟪V t x,V s y⟫| ≤ 2*C*r+C*L*|t-s|^2 := by
  have b₁ := (h.exchange ht hx hy.1).1.trans_le (h.exchange ht hx hy.1).2
  have b₂ := (abs_real_inner_le_norm (V t x) (B s y)).trans
    (mul_le_mul (h.unit ht hx.1) hy.2 (norm_nonneg _) h.cn)
  have b₃ := (abs_real_inner_le_norm (V t x) (B t y - B s y - (t-s) • V s y)).trans
    (mul_le_mul (h.unit ht hx.1) (h.linearize hs ht hy.1) (norm_nonneg _) h.cn)
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right] at b₃
  rw [← abs_mul]
  obtain ⟨p₁,p₂⟩ := abs_le.mp b₁
  obtain ⟨p₃,p₄⟩ := abs_le.mp b₂
  obtain ⟨p₅,p₆⟩ := abs_le.mp b₃
  exact abs_le.mpr ⟨by linarith only [p₁,p₄,p₆],by linarith only [p₂,p₃,p₅]⟩

end
end CoulombR12.SingularTimes
