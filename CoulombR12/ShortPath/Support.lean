import CoulombR12.ShortPath.Layout

/-! A successful star observation forces the two ordinary ends to be close in position and in phase. -/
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

def radius (F : FlowData a T) (C : ℝ) (m : ℕ) :=
  C+C^2+2*m*width F C

lemma radius_pos (F : FlowData a T) (cp : 1 ≤ C) (m : ℕ) : 0 < radius F C m := by
  have w := ShortFlow.width_pos F cp
  have p := zero_lt_one.trans_le cp
  unfold radius
  positivity

lemma triangle {E : Type} [NormedAddCommGroup E] (x y w z : E) {a b : ℝ}
    (one : ‖w-x‖ ≤ a) (two : ‖z-y‖ ≤ a) (three : ‖w-z‖ ≤ b) :
    ‖x-y‖ ≤ b+2*a := by
  rw [norm_sub_rev] at one
  linarith [norm_sub_le_norm_sub_add_norm_sub x w y,norm_sub_le_norm_sub_add_norm_sub w z y]

lemma Layout.support (h : Layout F C D t L p q P U τ)
    (l : Y ∈ good F C t p q P U τ a₀ x y) :
    ‖(coast F t x-coast F t y).1‖ ≤ radius F C (Fintype.card V) * L ∧
    ‖coast F t x-coast F t y‖ ≤ radius F C (Fintype.card V) * q := by
  have w := h.toBand.path l.1 a₀.left x h.peak
  have z := h.toBand.path l.1 a₀.right y h.peak
  have lp := h.lp
  have qp := h.star.qp
  have cp := zero_lt_one.trans_le h.star.cp
  have a := ShortFlow.width_pos F h.room.cp
  have v := gp F
  have le (X : ℝ) (p : 0 ≤ X) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a₀.nl.length_le_card) p
  have ri (X : ℝ) (p : 0 ≤ X) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a₀.nr.length_le_card) p
  constructor
  · have i := (box_mem.mp l.2).1.trans (mul_le_mul_of_nonneg_left h.big cp.le)
    refine (triangle _ _ _ _ (w.1.trans (le _ (by positivity))) (z.1.trans
      (ri _ (by positivity))) i).trans ?_
    unfold radius
    linarith only [mul_nonneg (sq_nonneg C) lp.le]
  have i := h.star.norm l.2
  refine (triangle _ _ _ _ (w.2.trans (le _ (by positivity))) (z.2.trans
    (ri _ (by positivity))) i).trans ?_
  unfold radius ShortFlow.width
  linarith only [mul_nonneg cp.le qp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (mul_nonneg cp.le qp.le)]

end
end CoulombR12.ShortPath
