import CoulombR12.ShortBranch.Track

/-! On a successful star test, one three-dimensional translation coordinate has diameter at most 4 C p divided by the active time factor. -/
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

variable (h : Band F C D t L P U τ m)
include h

lemma Band.single (a₀ : Y ∈ rectangle C P U)
    (len : l.length ≤ m) (unique : l.Nodup) (appears : i ∈ l)
    (same : ∀ j, j ≠ i → Y j = Y' j) (x : PhasePoint)
    (kind : L = factor b (τ i) t * side b (P i) (U i))
    (diff : Y i - Y' i = along b I) :
    1/2*factor b (τ i) t*‖I‖ ≤
      ‖(coast F t (follow F τ x Y l)-coast F t (follow F τ x Y' l)).1‖ := by
  induction l generalizing x with
  | nil => simp at appears
  | cons j l ih =>
    obtain ⟨n,u⟩ := List.nodup_cons.mp unique
    have l₀ : l.length ≤ m := by simp only [List.length_cons] at len;omega
    by_cases q : j = i
    · subst j
      exact h.changed a₀ l l₀ (fun k f => same k fun e => n (e ▸ f)) x kind diff
    rw [follow,follow,same _ q]
    exact ih l₀ u ((List.mem_cons.mp appears).resolve_left (Ne.symm q)) _

lemma Band.diameter (a₀ : Arms V) (le : a₀.left.length ≤ m) (ri : a₀.right.length ≤ m)
    (whole : Y ∈ rectangle C P U) (same : ∀ j, j ≠ i → Y j = Y' j)
    (kind : L = factor b (τ i) t * side b (P i) (U i))
    (diff : Y i - Y' i = along b I)
    (first : ‖(endGap F τ t a₀ x y Y).1‖ ≤ C*p)
    (second : ‖(endGap F τ t a₀ x y Y').1‖ ≤ C*p) :
    factor b (τ i) t * ‖I‖ ≤ 4*C*p := by
  have u := (norm_sub_le ..).trans (add_le_add first second)
  unfold endGap at u
  rw [←Prod.fst_sub,sub_sub_sub_comm] at u
  rcases a₀.all i with left|right
  · have r : follow F τ y Y a₀.right = follow F τ y Y' a₀.right :=
      fixed fun j e => same _ fun n => a₀.disjoint _ left (n ▸ e)
    rw [r,sub_self,sub_zero] at u
    linarith only [(h.single whole le a₀.nl left same x kind diff).trans u]
  have l : follow F τ x Y a₀.left = follow F τ x Y' a₀.left :=
    fixed fun j e => same _ fun n => a₀.disjoint _ (n ▸ e) right
  rw [l,sub_self,zero_sub,Prod.fst_neg,norm_neg] at u
  linarith only [(h.single whole ri a₀.nr right same y kind diff).trans u]

end
end CoulombR12.ShortBranch
