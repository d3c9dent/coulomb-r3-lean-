import CoulombR12.CycleDetails.Enlarge

/-! One constant for all lengths up to a fixed maximum. It is chosen before the loss exponent, the sample size and the edge scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CycleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section2.Background
open Returns OccupiedCycle
open CycleIntegral (orbits)
open CycleSpeed (touches)
open Lag (Circuit)
variable {V : Type} [Fintype V] {c : Circuit V} {i j e g : V}
    {a T B C D R M d η A U κ : ℝ} {K : Set PhasePoint} {F : FlowData a T}
    {p q t : V → ℝ} {W : Weights} {n m : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Force.go Density.move
set_option linter.unusedSectionVars false

def first (C R : ℝ) (k : ℕ) :=
  (C^7)^k * CycleRate.coin C (CycleFunds.volumeCap R) (C^2) k

def second (U R d : ℝ) (k : ℕ) :=
  first U R k * d^((k:ℤ)-4) * (U^2)^2 * Real.sqrt U

def third (C : ℝ) := C^12 * CycleBox.price^2

structure Uniform (C R d U A : ℝ) (m : ℕ) : Prop where
  pos : 0 < A
  one : ∀ k ≤ m, first C R k ≤ A
  two : ∀ k ≤ m, second U R d k ≤ A
  three : third C ≤ A

theorem uniform (C R d U : ℝ) (m : ℕ) : ∃ A : ℝ, Uniform C R d U A m := by
  let f := fun k => |first C R k| + |second U R d k|
  obtain ⟨j,_,h⟩ := Finset.exists_max_image (Finset.range (m+1)) f
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos m)⟩
  have g (k : ℕ) (hk : k ≤ m) : |first C R k| + |second U R d k| ≤ f j :=
    h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have jn : 0 ≤ f j := by unfold f;positivity
  refine ⟨1+f j+|third C|,by positivity,?_,?_,?_⟩
  · intro k hk
    linarith only [g k hk,le_abs_self (first C R k),abs_nonneg (second U R d k),
      abs_nonneg (third C)]
  · intro k hk
    linarith only [g k hk,le_abs_self (second U R d k),abs_nonneg (first C R k),
      abs_nonneg (third C)]
  linarith only [jn,le_abs_self (third C)]

theorem rewrite_bonus (U R d N η : ℝ) (k : ℕ) :
    bonus U R d N η k = second U R d k * N^η := by
  rw [bonus,OccupiedCycle.form,second,first];ring

end
end CoulombR12.CycleDetails
