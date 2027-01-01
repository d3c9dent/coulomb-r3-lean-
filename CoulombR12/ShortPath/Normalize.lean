import CoulombR12.ShortPath.Integral

/-! Cancellation of every nonstar spatial denominator gives exactly the stated speed product divided by q_star cubed. -/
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

def mass (C : ℝ) := C^6 * unitBallVolumeR3^2
def coefficient (C : ℝ) (m : ℕ) := 64*mass C^m
def ratio (q : ℝ) (U : V → ℝ) := (q^2 * ∏ i, U i^2)/q^3

lemma coeff_pos (cp : 1 ≤ C) (n : ℕ) : 0 < coefficient C n := by
  have l := zero_lt_one.trans_le cp
  have v := IntervalBackground.unitBallVolumeR3_pos
  unfold coefficient mass
  positivity

lemma box_mass (s : Sizes C p q) :
    ENNReal.ofReal ((p^3*q)⁻¹) * volume (box (C*p) (C*q)) =
      ENNReal.ofReal (mass C*q^2) := by
  have pp := s.pp
  have qp := s.qp
  have cp := zero_lt_one.trans_le s.cp
  rw [box_eq (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
  unfold mass content
  congr 1
  field_simp

lemma combined (h : Layout F C D t L p q P U τ) :
    density p q P U * (ENNReal.ofReal ((4*p/L)^3) * volume (rectangle C P U)) =
      ENNReal.ofReal (coefficient C (Fintype.card V) * ratio q U / L^3) := by
  have pp := h.star.pp
  have qp := h.star.qp
  have lp := h.lp
  have mn : 0 ≤ mass C := by unfold mass;positivity
  change _ * (_ * (Measure.pi (fun _ => volume)) (Set.pi univ
    (fun i => box (C*P i) (C*U i)))) = _
  rw [Measure.pi_pi,density,mul_mul_mul_comm,←Finset.prod_mul_distrib]
  have e : (∏ i, ENNReal.ofReal ((P i^3*U i)⁻¹) * volume (box (C*P i) (C*U i))) =
      ENNReal.ofReal (mass C^Fintype.card V * ∏ i, U i^2) := by
    rw [←Finset.card_univ,←Finset.prod_const,←Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg mn (sq_nonneg _))]
    exact Finset.prod_congr rfl fun i _ => box_mass (h.edge i).toSizes
  rw [e,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  unfold coefficient ratio
  congr 1
  field_simp
  ring

end
end CoulombR12.ShortPath
