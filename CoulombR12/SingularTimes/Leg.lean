import CoulombR12.SingularTimes.Small
import CoulombR12.Returns.Separation

/-! The block increment equation and its quadratic time remainder, for either time order. -/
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

/-- The velocity variation is allowed to be only Lipschitz in time.
The position increment is an oriented integral, including across jumps
of the prescribed acceleration. -/
structure Leg (B V : ℝ → Mat) (a b c C L : ℝ) : Prop where
  cp : 0 < c
  cn : 0 ≤ C
  ln : 0 ≤ L
  bound : ∀ t ∈ Icc a b, ‖V t‖ ≤ C
  lower : ∀ t ∈ Icc a b, ∀ x, c^2 * ‖x‖^2 ≤ ‖B t x‖^2 + ‖V t x‖^2
  sym : ∀ t ∈ Icc a b, ∀ x y, ⟪B t x,V t y⟫ = ⟪V t x,B t y⟫
  lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖V t - V s‖ ≤ L*|t-s|
  cont : ContinuousOn V (Icc a b)
  inc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, B t x - B s x = ∫ u in s..t, V u x

lemma Leg.unit (h : Leg B V a b c C L) (ht : t ∈ Icc a b) (e : ‖x‖ = 1) :
    ‖V t x‖ ≤ C :=
  ((V t).le_opNorm x).trans (by rw [e,mul_one];exact h.bound t ht)

lemma Leg.lipschitz (h : Leg B V a b c C L) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (e : ‖x‖ = 1) : ‖V t x - V s x‖ ≤ L*|t-s| :=
  ((V t - V s).le_opNorm x).trans (by rw [e,mul_one];exact h.lip s hs t ht)

theorem Leg.linearize (h : Leg B V a b c C L) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (e : ‖x‖ = 1) : ‖B t x - B s x - (t-s) • V s x‖ ≤ L*|t-s|^2 := by
  have i : IntervalIntegrable (fun u => V u x) volume s t :=
    ((h.cont.clm_apply continuousOn_const).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  rw [h.inc s hs t ht,←intervalIntegral.integral_const,←intervalIntegral.integral_sub i
    intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=L*|t-s|) (fun z hz => ?_)).trans_eq
    (by ring)
  have m := uIoc_subset_uIcc hz
  exact (h.lipschitz hs (uIcc_subset_Icc hs ht m) e).trans
    (mul_le_mul_of_nonneg_left (Local.length_le m) h.ln)

end
end CoulombR12.SingularTimes
