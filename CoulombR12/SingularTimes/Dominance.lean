import CoulombR12.SingularTimes.Inner
import CoulombR12.SingularTimes.Constants

/-! Diagonal dominance at separated times, in the original velocity norms. -/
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

lemma Leg.diag (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (ht : t ∈ Icc a b) (hx : Small (B t) r x) (sm : r < c/2) :
    5*q ≤ ‖V t x‖^2 := by
  have z := h.lower t ht x
  rw [hx.1,one_pow,mul_one] at z
  have e := pow_le_pow_left₀ (norm_nonneg _) (hx.2.trans sm.le) 2
  linarith only [z,e,g.diag,g.qp]

theorem Leg.off (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hx : Small (B t) r x) (hy : Small (B s) r y)
    (short : |t-s| ≤ δ) (sep : K*r < |t-s|) : |⟪V t x,V s y⟫| ≤ q := by
  have rn := (norm_nonneg _).trans hx.2
  have dp : 0 < |t-s| := (mul_nonneg g.kp.le rn).trans_lt sep
  have n := mul_nonneg h.cn h.ln
  have e := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left short n).trans g.length) dp.le
  have f := mul_le_mul_of_nonneg_right g.gain rn
  have i := mul_le_mul_of_nonneg_left sep.le (half_pos g.qp).le
  exact le_of_mul_le_mul_left ((h.cross ht hs hx hy).trans
    (by linarith only [e,f,i])) dp

theorem Leg.angle (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hx : Small (B t) r x) (hy : Small (B s) r y)
    (short : |t-s| ≤ δ) (sep : K*r < |t-s|) :
    4 * |⟪V t x,V s y⟫| < ‖V t x‖ * ‖V s y‖ := by
  have i := h.diag g ht hx (g.radius short sep)
  have j := h.diag g hs hy (g.radius short sep)
  have e := h.off g ht hs hx hy short sep
  rcases le_total ‖V t x‖ ‖V s y‖ with a | a
  · linarith only [i,e,g.qp,mul_le_mul_of_nonneg_left a (norm_nonneg (V t x))]
  linarith only [j,e,g.qp,mul_le_mul_of_nonneg_right a (norm_nonneg (V s y))]

end
end CoulombR12.SingularTimes
