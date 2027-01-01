import CoulombR12.FixedDetails.Radial

/-! The centrifugal term is nonnegative. The difference of the two external fields costs at most twice their uniform bound. -/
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

lemma centrifugal (y v g : R3) : inner ℝ y g / ‖y‖ ≤ curvature y v g := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  rw [sq_abs,mul_pow,mul_comm] at h
  exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr h) (by positivity))

lemma force (B : IntervalBackground) (N t : ℝ) (x : Pair) :
    diff (driftOnInterval B N t x) =
      (B.E t x.1.1 - B.E t x.2.1) + (2/N) • coulombK (sep x) := by
  simp only [diff,driftOnInterval,externalOnInterval,pos,Prod.mk_add_mk,
    pairForce,div_eq_mul_inv,mul_smul,two_smul]
  abel

theorem lower (B : IntervalBackground) (np : 0 < N) (p : 0 < ‖sep (X t)‖) :
    2/(N*‖sep (X t)‖^2) - 2*B.Emax ≤ accel B N X t := by
  let g := B.E t (X t).1.1 - B.E t (X t).2.1
  have e : ‖g‖ ≤ 2*B.Emax := (norm_sub_le _ _).trans (by
    rw [two_mul]; exact add_le_add (B.hE_bound_global ..) (B.hE_bound_global ..))
  have u : -(2*B.Emax) ≤ inner ℝ (sep (X t)) g / ‖sep (X t)‖ := by
    rw [le_div_iff₀ p,neg_mul,mul_comm,neg_le]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left e p.le))
  unfold accel
  apply le_trans _ (centrifugal ..)
  rw [force,inner_add_right,real_inner_smul_right,inner_coulombK_self,add_div]
  rw [show (2/N)*‖sep (X t)‖⁻¹ / ‖sep (X t)‖ = 2/(N*‖sep (X t)‖^2) by field_simp]
  show _ ≤ inner ℝ (sep (X t)) g / ‖sep (X t)‖ + _
  linarith only [u]

end
end CoulombR12.FixedDetails
