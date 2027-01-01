import CoulombR12.ClampedField.Solution

/-! Half-trajectory values and uniform velocity estimates on a closed interval, also at its initial point. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

def accel (s : ℝ) (u : R3) := curve a₀ (P.input a₀ y (P.velocity a₀ y h u)) s
def dVel (s : ℝ) (u : R3) := curve a₀ (P.velocity a₀ y h u) s
def pos (s : ℝ) (u : R3) := y + ∫ r in (0:ℝ)..s, P.dVel a₀ y h r u
def impulseAt (s : ℝ) (u : R3) := ∫ r in (0:ℝ)..s, P.accel a₀ y h r u

lemma accel_cont (u : R3) : Continuous (fun t => P.accel a₀ y h t u) := cont_curve a₀ _
lemma velocity_cont (u : R3) : Continuous (fun t => P.dVel a₀ y h t u) := cont_curve a₀ _

lemma evaluated (ht : t ∈ Icc 0 H) (u : R3) :
    P.accel a₀ y h t u = P.force t (P.pos a₀ y h t u) := by
  rw [accel,at_curve a₀ _ ht,input_at];rfl

lemma evaluated_vel (ht : t ∈ Icc 0 H) (u : R3) :
    P.dVel a₀ y h t u = u + (2:ℝ) • P.impulseAt a₀ y h t u := by
  let s : Seg H := ⟨t,ht⟩
  have a := congrArg (fun f : Path H R3 => f s)
    (sub_eq_iff_eq_add.mp (P.relation a₀ y h u))
  rw [dVel,at_curve a₀ _ ht]
  exact a

lemma integral_eval (ht : t ∈ Icc 0 H) (u : R3) :
    P.impulseAt a₀ y h t u = P.half a₀ y (P.velocity a₀ y h u) ⟨t,ht⟩ := rfl

lemma force_variation (ht : t ∈ Icc 0 H) (u v : R3) :
    ‖P.accel a₀ y h t u - P.accel a₀ y h t v‖ ≤
      (P.slope/(P.p+P.q*t)^3 * (t*2)) * ‖u-v‖ := by
  rw [accel,accel,at_curve a₀ _ ht,at_curve a₀ _ ht]
  apply (P.diff a₀ y _ _ ⟨t,ht⟩).trans
  have j := ht.1
  have r := P.slope_pos
  have pp := P.hp
  have qp := P.hq
  change P.slope/(P.p+P.q*t)^3 * (t * ‖_‖) ≤ _
  rw [mul_assoc _ (t*2),mul_assoc t]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (P.stability a₀ y h u v) ht.1) (by positivity)

lemma impulse_variation (ht : t ∈ Icc 0 H) (u v : R3) :
    ‖P.impulseAt a₀ y h t u - P.impulseAt a₀ y h t v‖ ≤
      2*P.small * ‖u-v‖ := by
  rw [P.integral_eval a₀ y h ht,P.integral_eval a₀ y h ht]
  apply (P.half_step a₀ y _ _ ⟨t,ht⟩).trans
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.stability a₀ y h u v) P.small_pos.le

end Scale

end
end CoulombR12.ClampedField
