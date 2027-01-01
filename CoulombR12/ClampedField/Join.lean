import CoulombR12.ClampedField.Half

/-! Join the two half trajectories at the common measured position, reversing the initial velocity on the incoming half. -/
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

def aroundPin (σ t : ℝ) (u : R3) :=
  if t ≤ σ then P.accel a₀ y h (σ-t) (-u) else P.accel a₀ y h (t-σ) u

lemma initial (u : R3) : P.accel a₀ y h 0 u = P.force 0 y := by
  rw [P.evaluated a₀ y h (left_mem_Icc.mpr a₀)]
  simp [pos]

lemma before (ht : t ≤ σ) (u : R3) :
    P.aroundPin a₀ y h σ t u = P.accel a₀ y h (σ-t) (-u) := ite_eq_left ht

lemma after (ht : σ ≤ t) (u : R3) :
    P.aroundPin a₀ y h σ t u = P.accel a₀ y h (t-σ) u := by
  rcases ht.eq_or_lt with rfl | l
  · rw [before _ _ _ _ le_rfl,sub_self,P.initial,P.initial]
  exact ite_eq_right l.not_ge

lemma around_cont (σ : ℝ) (u : R3) : Continuous (fun t => P.aroundPin a₀ y h σ t u) := by
  unfold aroundPin
  apply Continuous.if_le ((P.accel_cont a₀ y h (-u)).comp (continuous_const.sub continuous_id))
    ((P.accel_cont a₀ y h u).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const
  intro t ht
  change t = σ at ht
  subst t
  simp [P.initial]

def rate (σ t : ℝ) (u : R3) := ∫ r in σ..t, P.aroundPin a₀ y h σ r u

def speed (σ t : ℝ) (u : R3) := u + (2:ℝ) • P.rate a₀ y h σ t u

def solution (σ t : ℝ) (u : R3) := y + ∫ r in σ..t, P.speed a₀ y h σ r u

end Scale

end
end CoulombR12.ClampedField
