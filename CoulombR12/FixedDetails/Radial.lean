import CoulombR12.AnchorDetails.Physical
import CoulombR12.IntervalAnchor.AnchorEquations

/-! Radial velocity and its derivative on the fixed pair with the field evaluated separately at both endpoints. -/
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

def vel (z : Pair) := z.1.2 - z.2.2
def speedR (X : ℝ → Pair) (t : ℝ) := inner ℝ (sep (X t)) (vel (X t)) / ‖sep (X t)‖
def diff (z : R3 × R3) := z.1-z.2
def curvature (x v g : R3) := (‖v‖^2 * ‖x‖^2 - (inner ℝ x v)^2) / ‖x‖^3 +
  inner ℝ x g / ‖x‖
def accel (B : IntervalBackground) (N : ℝ) (X : ℝ → Pair) (t : ℝ) :=
  curvature (sep (X t)) (vel (X t)) (diff (driftOnInterval B N t (X t)))

lemma velocity (d : DifferentialOnInterval B N X t) (p : 0 < ‖sep (X t)‖) :
    HasDerivAt (fun r => ‖sep (X r)‖) (speedR X t) t := by
  have u : HasDerivAt (fun r => sep (X r)) (vel (X t)) t := d.x₁.sub d.x₂
  have h := u.norm_sq.sqrt (pow_ne_zero 2 p.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  exact h.congr_deriv (by unfold speedR; field_simp)

lemma speed_bound (p : 0 < ‖sep (X t)‖) : |speedR X t| ≤ ‖vel (X t)‖ := by
  rw [speedR,abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm]
  exact abs_real_inner_le_norm _ _

theorem second (d : DifferentialOnInterval B N X t) (p : 0 < ‖sep (X t)‖) :
    HasDerivAt (speedR X) (accel B N X t) t := by
  have u : HasDerivAt (fun r => sep (X r)) (vel (X t)) t := d.x₁.sub d.x₂
  have v : HasDerivAt (fun r => vel (X r)) (diff (driftOnInterval B N t (X t))) t := by
    refine (d.v₁.sub d.v₂).congr_deriv ?_
    simp only [diff,driftOnInterval,pos,externalOnInterval,Prod.mk_add_mk,sub_eq_add_neg]
  refine ((u.inner ℝ v).div (velocity d p) p.ne').congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  unfold speedR accel curvature
  field_simp
  ring

end
end CoulombR12.FixedDetails
