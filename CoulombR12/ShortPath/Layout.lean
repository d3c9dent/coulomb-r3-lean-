import CoulombR12.ShortPath.Section

/-! The active test is chosen by the propagated width; the bound includes the case in which the star itself attains it. -/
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

/-- p,q,t are the spatial radius, speed scale and date at the star.
P,U,τ are the remaining test data, in any order on the two arms. -/
structure Layout (F : FlowData a T) (C D t L p q : ℝ) (P U τ : V → ℝ) : Prop
    extends Band F C D t L P U τ (Fintype.card V) where
  star : Sizes C p q
  date : t ∈ Icc (-a) T
  peak : ∀ i, U i ≤ q
  big : p ≤ L
  attained : L = p ∨ ∃ (i : V) (b : Bool),
    L = factor b (τ i) t * side b (P i) (U i)

def good (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) :=
  rectangle C P U ∩ endGap F τ t a₀ x y ⁻¹' box (C*p) (C*q)

lemma good_m (F : FlowData a T) (C t p q : ℝ) (P U τ : V → ℝ) (a₀ : Arms V)
    (x y : PhasePoint) : MeasurableSet (good F C t p q P U τ a₀ x y) :=
  (ShortBranch.rect_m ..).inter (box_m.preimage (ShortBranch.gap_m ..))

variable (h : Layout F C D t L p q P U τ)
include h

lemma Layout.lp : 0 < L := h.star.pp.trans_le h.big

lemma Layout.fraction (a₀ : Arms V) (x y : PhasePoint)
    (i : V) (b : Bool) (kind : L = factor b (τ i) t * side b (P i) (U i))
    (u : Y ∈ good F C t p q P U τ a₀ x y)
    (w : Y' ∈ good F C t p q P U τ a₀ x y)
    (same : ∀ j, j ≠ i → Y j = Y' j) (e : Y i-Y' i = along b I) :
    ‖I‖ ≤ (4*C*p/L) * side b (P i) (U i) := by
  have d := h.toBand.diameter a₀ a₀.nl.length_le_card a₀.nr.length_le_card u.1 same
    kind e (box_mem.mp u.2).1 (box_mem.mp w.2).1
  have k : 0 < side b (P i) (U i) := by
    cases b
    · exact (h.edge i).pp
    exact (h.edge i).qp
  rw [div_mul_eq_mul_div,le_div_iff₀ h.lp,kind]
  linarith only [mul_le_mul_of_nonneg_right d k.le]

theorem Layout.price [DecidableEq V] (a₀ : Arms V) (x y : PhasePoint) :
    volume (good F C t p q P U τ a₀ x y) ≤
      ENNReal.ofReal ((4*p/L)^3) * volume (rectangle C P U) := by
  have lp := h.lp
  have cp := zero_lt_one.trans_le h.room.cp
  have pp := h.star.pp
  rcases h.attained with e | ⟨i,b,kind⟩
  · refine (measure_mono inter_subset_left).trans (le_mul_of_one_le_left bot_le ?_)
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ((one_le_div lp).mpr (by linarith)))
  rw [show 4*p/L = 4*C*p/L/C by field_simp]
  apply sliced (good_m ..) inter_subset_left i
  intro Y
  refine section_bound (b:=b) ((good_m ..).preimage (measurable_update Y)) cp
    (by positivity) (h.edge i).pp (h.edge i).qp ?_ ?_
  · intro z a
    simpa only [update_self] using a.1 i (mem_univ _)
  intro z u w v I e
  exact h.fraction a₀ x y i b kind u v
    (fun j jn => by simp only [update_of_ne jn]) (by simpa only [update_self] using e)

end
end CoulombR12.ShortPath
