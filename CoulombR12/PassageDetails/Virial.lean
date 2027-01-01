import CoulombR12.PassageDetails.Position

/-! A virial inequality written in the physical velocity v, with explicit error from g and the unaltered field coefficient D₀. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PassageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open Passages
variable {P : IsolatedPair} {B : Bounds} {a b t s q x y p c d Q M L T : ℝ}
set_option synthInstance.maxSize 8192

def density (P : IsolatedPair) (t : ℝ) := ‖P.v t‖^2 + 2/(P.N*P.r t)
def flux (P : IsolatedPair) (t : ℝ) :=
  ‖P.u t‖^2 + 2/(P.N*P.r t) - (P.ε₀*P.Q)*‖P.u t‖ - P.D₀*P.r t^2

lemma mass_cont (P : IsolatedPair) : ContinuousOn (density P) (Icc 0 P.s) :=
  (P.hv_cont.norm.pow 2).add (continuousOn_const.div
    (continuousOn_const.mul P.r_cont) fun _ h => (mul_pos P.hN (P.r_pos h)).ne')

lemma flux_cont (P : IsolatedPair) : ContinuousOn (flux P) (Icc 0 P.s) :=
  (((P.hu_cont.norm.pow 2).add (continuousOn_const.div
    (continuousOn_const.mul P.r_cont) fun _ h => (mul_pos P.hN (P.r_pos h)).ne')).sub
      (continuousOn_const.mul P.hu_cont.norm)).sub (continuousOn_const.mul (P.r_cont.pow 2))

lemma cross (h : Condition B P) (ht : t ∈ Icc 0 P.s) :
    density P t ≤ flux P t + (3*B.M+1)*P.ε₀*P.Q^2 + P.D₀*P.r t^2 := by
  have e : ‖P.v t‖ ≤ ‖P.u t‖ + P.ε₀*P.Q := by
    rw [P.hv_eq t ht]
    exact (norm_add_le ..).trans (add_le_add le_rfl (P.hg_le t ht))
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  have b := mul_le_mul_of_nonneg_left (h.size ht).1 (mul_nonneg P.hε₀ P.hQ.le)
  have d := mul_le_mul_of_nonneg_left h.eps (mul_nonneg P.hε₀ (sq_nonneg P.Q))
  unfold density flux
  linarith only [a,b,d]

lemma ends (h : Condition B P) (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    ⟪P.y b,P.u b⟫ - ⟪P.y a,P.u a⟫ ≤ B.M * P.Q * (P.r a + P.r b) := by
  have k (t) (m : t ∈ Icc 0 P.s) : |⟪P.y t,P.u t⟫| ≤ P.r t * (B.M * P.Q) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (h.size m).1 (P.r_pos m).le)
  linarith only [(abs_le.mp (k a ha)).1,(abs_le.mp (k b hb)).2]

end
end CoulombR12.PassageDetails
