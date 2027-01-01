import CoulombR12.RoughError.Scale

/-! The trace at the retained-weight threshold costs only a constant times log N times the principal term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RoughError
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Primitive Returns
open scoped Interval
open Asymptotics
variable {N D G : ℝ}
set_option synthInstance.maxSize 8192

variable {A C x : ℝ}

def factor (C A : ℝ) := 1 + C*Real.sqrt A

lemma leading (c : 0 ≤ C) : 1 ≤ factor C A :=
  le_add_of_nonneg_right (mul_nonneg c (Real.sqrt_nonneg _))

theorem trace (hn : 3 ≤ N) (c : 0 < C) (a : 0 < A) (h : x ≤ N^reduced.threshold) :
    C * Real.sqrt (A*Real.log N*x/N) ≤ factor C A * Real.log N * principal N := by
  have np : 0 < N := by linarith
  have y := one_lt_log_of_three_le hn
  have lp := zero_lt_one.trans y
  have z : Real.sqrt (N ^ reduced.threshold / N) = principal N := by
    rw [principal_eq np,Real.sqrt_eq_rpow,Real.div_rpow (by positivity) np.le,exponent,
      ←Real.rpow_mul np.le,←Real.rpow_sub np]
    congr 1
    ring
  have q : Real.sqrt (Real.log N) ≤ Real.log N := by
    rw [Real.sqrt_le_iff]
    exact ⟨lp.le,by nlinarith⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) np.le)) c.le) ?_
  have pn : 0 < principal N := by rw [principal_eq np];positivity
  rw [mul_div_assoc,Real.sqrt_mul (by positivity),z,Real.sqrt_mul a.le]
  calc
    _ = C*Real.sqrt A * Real.sqrt (Real.log N) * principal N := by ring
    _ ≤ _ := by
      have v : C*Real.sqrt A ≤ factor C A := le_add_of_nonneg_left zero_le_one
      have g := (leading (A:=A) c.le)
      gcongr

lemma transfer {l : Primitive.Level} (hn : 1 ≤ N) : price full N ≤ price l N :=
  Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg l.max)

end
end CoulombR12.RoughError
