import CoulombR12.FixedDetails.Run

/-! Integration over any closed subinterval controls the two-body impulse by the endpoint radial speeds and the external work bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open scoped Interval RealInnerProductSpace
variable {B : IntervalBackground} {N s t C τ a b L : ℝ} {X : ℝ → Pair} {x : Pair}
set_option synthInstance.maxSize 8192

def pairNorm (N : ℝ) (X : ℝ → Pair) (u : ℝ) := (N*‖sep (X u)‖^2)⁻¹

lemma pairNorm_cont (h : Motion B N L X) : ContinuousOn (pairNorm N X) (Icc 0 B.T) :=
  (continuousOn_const.mul ((h.c.fst.fst.sub h.c.snd.fst).norm.pow 2)).inv₀
    (fun t ht => (mul_pos h.np (pow_pos (h.pos t ht) _)).ne')

theorem impulse (h : Motion B N L X) (ha : a ∈ Icc 0 B.T) (hb : b ∈ Icc 0 B.T) (ab : a ≤ b) :
    2 * (∫ r in a..b, pairNorm N X r) ≤ speedR X b - speedR X a + 2*B.Emax*(b-a) := by
  have sub := uIcc_subset_Icc ha hb
  have i := ((continuous h).mono sub).intervalIntegrable (μ:=volume)
  have j := ((pairNorm_cont h).mono sub).intervalIntegrable (μ:=volume)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => second (h.eq _ (sub ht)) (h.pos _ (sub ht))) i
  rw [←d,←intervalIntegral.integral_const_mul, mul_comm (2*B.Emax),
      ←smul_eq_mul, ←intervalIntegral.integral_const, ←intervalIntegral.integral_add i
        intervalIntegrable_const]
  refine intervalIntegral.integral_mono_on ab (j.const_mul _) (i.add intervalIntegrable_const)
    (fun r hr => ?_)
  rw [←sub_le_iff_le_add,pairNorm,←div_eq_mul_inv]
  exact lower B h.np (h.pos r (Icc_subset_Icc ha.1 hb.2 hr))

theorem total (h : Motion B N L X) (ha : a ∈ Icc 0 B.T) (hb : b ∈ Icc 0 B.T) (ab : a ≤ b) :
    (∫ r in a..b, pairNorm N X r) ≤ 2*L + B.Emax*(b-a) := by
  linarith only [impulse h ha hb ab,(le_abs_self _).trans (speed h hb),
    (neg_le_abs _).trans (speed h ha)]

end
end CoulombR12.FixedDetails
