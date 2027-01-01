import CoulombR12.ShortPath.Support

/-! Exact physical-phase integral before and after the triangular change of coordinates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : Bool}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}

variable [Fintype V]

def density (p q : ℝ) (P U : V → ℝ) :=
  ENNReal.ofReal ((p^3*q)⁻¹) * ∏ i, ENNReal.ofReal ((P i^3*U i)⁻¹)

variable [DecidableEq V]

/-- Only the interior initial phases are integrated. Each arm is oriented
from the prescribed endpoint towards the star. -/
def tests (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Z : V → PhasePoint) :=
  atom C p q (trueGap F t a₀ x y Z) *
    ∏ i, atom C (P i) (U i) (chart F τ a₀ x y Z i)

def integral (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) := ∫⁻ Z, tests F C t p q P U τ a₀ x y Z

lemma pull (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Z : V → PhasePoint) :
    tests F C t p q P U τ a₀ x y Z =
      (good F C t p q P U τ a₀ x y).indicator (fun _ => density p q P U)
        (chart F τ a₀ x y Z) := by
  let Y := chart F τ a₀ x y Z
  have e := ShortBranch.exact_gap F τ t a₀ x y Z
  unfold tests
  rw [← e]
  by_cases h : Y ∈ good F C t p q P U τ a₀ x y
  · rw [indicator_of_mem h,atom,indicator_of_mem (show endGap F τ t a₀ x y Y ∈ box (C*p) (C*q) from h.2),density]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [atom,indicator_of_mem (show Y i ∈ box (C*P i) (C*U i) from h.1 i (mem_univ _))]
  rw [indicator_of_notMem h]
  by_cases v : endGap F τ t a₀ x y Y ∈ box (C*p) (C*q)
  · have g : ¬ ∀ i, Y i ∈ box (C*P i) (C*U i) :=
      fun z => h ⟨fun i _ => z i,v⟩
    obtain ⟨i,d⟩ := not_forall.mp g
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [atom,indicator_of_notMem d]),mul_zero]
  rw [atom,indicator_of_notMem v,zero_mul]

theorem exchange (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) :
    integral F C t p q P U τ a₀ x y =
      density p q P U * volume (good F C t p q P U τ a₀ x y) := by
  rw [←lintegral_indicator_const (good_m ..),integral]
  have m := ShortBranch.chart_mp F τ a₀ x y
  refine (lintegral_congr (pull F C t p q P U τ a₀ x y)).trans ?_
  exact m.lintegral_comp (measurable_const.indicator (good_m ..))

end
end CoulombR12.ShortPath
