import CoulombR12.ShortBranch.Advance

/-! The two end phases stay fixed, even if the star is the first or the last test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortBranch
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

/-- Nonstar tests are listed on two arms from the two prescribed ends.
The star is implicit and is applied between the two tips. -/
structure Arms (V : Type) where
  left : List V
  right : List V
  nl : left.Nodup
  nr : right.Nodup
  disjoint : ∀ i ∈ left, i ∉ right
  all : ∀ i : V, i ∈ left ∨ i ∈ right

def endGap (F : FlowData a T) (τ : V → ℝ) (t : ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Y : V → PhasePoint) : PhasePoint :=
  coast F t (follow F τ x Y a₀.left) - coast F t (follow F τ y Y a₀.right)

def trueGap (F : FlowData a T) (t : ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Z : V → PhasePoint) : PhasePoint :=
  coast F t (tip x Z a₀.left) - coast F t (tip y Z a₀.right)

lemma gap_m (F : FlowData a T) (τ : V → ℝ) (t : ℝ) (a₀ : Arms V)
    (x y : PhasePoint) : Measurable (endGap F τ t a₀ x y) :=
  ((coast_m F t).comp (follow_m F τ a₀.left (fun _ => x) measurable_const)).sub
    ((coast_m F t).comp (follow_m F τ a₀.right (fun _ => y) measurable_const))

variable [DecidableEq V] {a₀ : Arms V}

def chart (F : FlowData a T) (τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Z : V → PhasePoint) :=
  read F τ y (read F τ x Z a₀.left) a₀.right

lemma chart_left (e : i ∈ a₀.left) :
    chart F τ a₀ x y Z i = read F τ x Z a₀.left i :=
  unchanged (a₀.disjoint _ e)

lemma chart_right (e : i ∈ a₀.right) :
    chart F τ a₀ x y Z i = read F τ y Z a₀.right i :=
  inside (fun _ hj => unchanged fun t => a₀.disjoint _ t hj) e

lemma exact_gap (F : FlowData a T) (τ : V → ℝ) (t : ℝ) (a₀ : Arms V)
    (x y : PhasePoint) (Z : V → PhasePoint) :
    endGap F τ t a₀ x y (chart F τ a₀ x y Z) = trueGap F t a₀ x y Z := by
  unfold endGap trueGap
  rw [recover a₀.nl (fun _ e => chart_left e),recover a₀.nr (fun _ e => chart_right e)]

lemma chart_mp [Fintype V] (F : FlowData a T) (τ : V → ℝ)
    (a₀ : Arms V) (x y : PhasePoint) :
    MeasurePreserving (chart F τ a₀ x y) volume volume :=
  (read_mp F τ a₀.right a₀.nr (fun _ => y) measurable_const (by intros;rfl)).comp
    (read_mp F τ a₀.left a₀.nl (fun _ => x) measurable_const (by intros;rfl))

end
end CoulombR12.ShortBranch
