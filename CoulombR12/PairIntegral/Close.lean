import CoulombR12.PairIntegral.Strip

/-! For a very small time lag the two outer orbits must be spatially close at the first date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}

open LaunchPrice (gap fine cut pay)
open CycleVisit (gain gp)
open FreeDwell (duration duration_pos size)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

def sep (n : ℕ) (E : ℝ) (x z : PhasePoint) :=
  (n:ℝ)^(-(1/3:ℝ)) ≤ E * dist x z

def radius (C : ℝ) := 2*C + gain F * C^2

lemma radius_nn (cn : 0 ≤ C) : 0 ≤ radius F C := by
  unfold radius
  positivity [gp F]

def close (n : ℕ) (C E : ℝ) (x z : PhasePoint) :=
  {s ∈ Icc (-a) T | sep n E x z ∧ ‖(coast F s x-coast F s z).1‖ ≤ radius F C * gap n}

lemma close_m (n : ℕ) (C E : ℝ) (x z : PhasePoint) :
    MeasurableSet (close F n C E x z) :=
  measurableSet_Icc.inter ((MeasurableSet.const _).inter
    (measurableSet_le (((FreeDwell.coast_m F).comp (measurable_id.prodMk measurable_const)).sub
      ((FreeDwell.coast_m F).comp (measurable_id.prodMk measurable_const))).fst.norm measurable_const))

lemma in_close (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (fi : fine i) (fj : fine j)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (h : sep n E x z) (l : |t-s| ≤ gap n) (k : raw F i j x z y s t ≠ 0) :
    s ∈ close F n C E x z := by
  have c := zero_lt_one.trans_le cp
  have h₀ := (LaunchPrice.scale_pair n₁).1
  have l₁ := Lag.box_mem.mp (active F i (left_ne_zero_of_mul k))
  have l₂ := Lag.box_mem.mp (active F j (right_ne_zero_of_mul k))
  have low := l₁.1.trans (mul_le_mul_of_nonneg_left (fi.2.trans h₀) c.le)
  have mid := l₂.1.trans (mul_le_mul_of_nonneg_left (fj.2.trans h₀) c.le)
  have s₁ : ‖coast F t y - coast F t z‖ ≤ C^2 := by
    rw [Prod.norm_def,sq]
    have q := mul_le_of_le_one_right c.le j.top
    exact max_le (l₂.1.trans (mul_le_mul_of_nonneg_left (j.up.trans q) c.le))
      (l₂.2.trans (q.trans (le_mul_of_one_le_left c.le cp)))
  have change := CycleVisit.travel F ht hs y z
  rw [abs_sub_comm] at change
  have reach := change.trans (mul_le_mul (mul_le_mul_of_nonneg_left s₁ (gp F).le)
    l (abs_nonneg _) (by positivity [gp F]))
  have e : (coast F s x-coast F s z).1 = (coast F s x-coast F s y).1 +
      ((coast F s y-coast F s z).1-(coast F t y-coast F t z).1) +
        (coast F t y-coast F t z).1 := by simp only [Prod.fst_sub];abel
  refine ⟨hs,h,?_⟩
  rw [e,radius]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add low reach)) mid).trans_eq (by ring))

end
end CoulombR12.PairIntegral
