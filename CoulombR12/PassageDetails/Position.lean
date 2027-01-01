import CoulombR12.PassageDetails.Derivative

/-! The integral of the squared separation, with the coefficients and interval length in the manuscript. -/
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

def kinetic (P : IsolatedPair) (a b : ℝ) := ∫ t in a..b, ‖P.v t‖^2
def potential (P : IsolatedPair) (a b : ℝ) := ∫ t in a..b, P.r t ^ 2

lemma position (P : IsolatedPair) (ab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    potential P a b ≤ 2*(b-a)*(P.r a + P.r b)^2 + 2*(b-a)^2*kinetic P a b := by
  have n : 0 ≤ kinetic P a b := intervalIntegral.integral_nonneg ab fun t _ => sq_nonneg _
  have sub := Icc_subset_Icc ha.1 hb.2
  let F := 2*(P.r a + P.r b)^2 + 2*(b-a)*kinetic P a b
  have e (t) (ht : t ∈ Icc a b) : P.r t ^ 2 ≤ F := by
    have g := P.radius_sq_le_local_speed ab ha hb ht
    change P.r t ^ 2 ≤ 2*P.r a^2 + 2*(t-a)*kinetic P a b at g
    unfold F
    exact g.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.r_pos ha).le
        (le_add_of_nonneg_right (P.r_pos hb).le) 2) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub ht.2 (le_refl a)) (by norm_num)) n))
  have i := ((P.r_cont.mono sub).pow 2).intervalIntegrable_of_Icc (μ:=volume) ab
  exact (intervalIntegral.integral_mono_on ab i intervalIntegrable_const e).trans_eq
    (by rw [intervalIntegral.integral_const,smul_eq_mul];unfold F;ring)

end
end CoulombR12.PassageDetails
