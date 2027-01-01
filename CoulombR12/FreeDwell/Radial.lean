import CoulombR12.FreeDwell.Law
import CoulombR12.VelocityCap.Ball

/-! The velocity cap for launch:crudeW, including the singular central value. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeDwell
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast gain gp travel_bound)
open ShortFlow (path slope path_eq)
open OneKernel (Track)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t l r d p q u v C E D L R K : ℝ} {F : FlowData a T}
  {x y z w : PhasePoint} {I : Set ℝ}

/-- Infinite at the centre, so the pointwise bound needs no puncture.
It agrees almost everywhere with the ordinary inverse norm. -/
def cap (r : ℝ) := (closedBall (0:R3) r).indicator
  (fun z : R3 => (ENNReal.ofReal ‖z‖)⁻¹)

lemma cap_m (r : ℝ) : Measurable (cap r) :=
  (measurable_id.norm.ennreal_ofReal.inv).indicator measurableSet_closedBall

theorem cap_price (rn : 0 ≤ r) (z : R3) :
    (∫⁻ v, cap r (v-z)) = ENNReal.ofReal (2*Real.pi*r^2) := by
  rw [lintegral_sub_right_eq_self (cap r) z,cap,lintegral_indicator measurableSet_closedBall,
    ←VelocityCap.central rn,ofReal_integral_eq_lintegral_ofReal
      (VelocityCap.closed 0 rn).1
      (Eventually.of_forall fun x => inv_nonneg.mpr (norm_nonneg _))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ((volume : Measure R3).ae_ne 0)] with x hx
  exact (ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hx)).symm

lemma radial (hs : s ∈ Icc (-a) T) (cp : 1 ≤ C) (pp : 0 < p) (qp : 0 < q)
    (up : p ≤ C*q) :
    W F C p q x y ≤ ENNReal.ofReal (factor F C p q) *
      cap (extent F C q) ((coast F s x).2 - (coast F s y).2) := by
  by_cases h : W F C p q x y = 0
  · exact h.le.trans bot_le
  have sub : ‖(coast F s x).2-(coast F s y).2‖ ≤ size F s x y :=
    norm_snd_le (coast F s x - coast F s y)
  have c := zero_lt_one.trans_le cp
  rw [cap,indicator_of_mem (mem_closedBall_zero_iff.mpr (sub.trans (support hs cp up qp h)))]
  by_cases e : (coast F s x).2 - (coast F s y).2 = 0
  · rw [e,norm_zero,ENNReal.ofReal_zero,ENNReal.inv_zero,ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (factor_pos F c pp qp)).ne']
    exact le_top
  have t := (norm_pos_iff.mpr e).trans_le sub
  refine (bill hs c pp qp t).trans ?_
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (factor_pos F c pp qp).le,
    ENNReal.ofReal_inv_of_pos t]
  exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal sub)) _

end
end CoulombR12.FreeDwell
