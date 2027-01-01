import CoulombR12.OverlapDetails.Estimates
import CoulombR12.Returns.TwoFlights

/-! Evaluate the product of both density norms after the launch shifts and the force errors have been accounted for. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OverlapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section2.Background
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

theorem exact_cost {A B x y : ℝ} (hp : 0 < p)
    (a : x^2*doubleVolume p ≤ A) (b : y^2*doubleVolume p ≤ B) :
    64*unitBallVolumeR3*p^3*x*y ≤ 8*Real.sqrt (A*B) := by
  have v := (positive p hp).le
  have ax := (mul_nonneg (sq_nonneg _) v).trans a
  have by' := (mul_nonneg (sq_nonneg _) v).trans b
  have u := mul_le_mul a b (mul_nonneg (sq_nonneg _) v) ax
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (8:ℝ),Real.sq_sqrt (mul_nonneg ax by')]
  refine le_trans (b:=8^2 * (x^2*doubleVolume p * (y^2*doubleVolume p))) ?_
    (mul_le_mul_of_nonneg_left u (by norm_num))
  unfold doubleVolume
  exact le_of_eq (by ring)

/-- All factors here are the true L² norms over the complete product
including the dates and the terminal position. The two prescribed
forces are independent parameters and may vanish. -/
theorem two_flights {ν : Measure PhasePoint} {η D B : ℝ}
    (h : returnCondition W P) (S : Threshold W ν)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K L : Set PhasePoint) (m : IsCompact K) (l : IsCompact L),
      Buffered S c n K → Buffered S c n L → ∀ (H G : Force T) (b b' : Offset D)
      (p : ℝ), (n:ℝ)^(-B) ≤ p →
      64*unitBallVolumeR3*p^3 *
        normTwo (flight P H b m.measurableSet) R p (away T R d) *
        normTwo (flight P G b' l.measurableSet) R p (away T R d) ≤
        (n:ℝ)^η * Real.sqrt ((p+H.cost)^3 * (p+G.cost)^3) := by
  filter_upwards [flight_power h S hR hd hD (half_pos he) hB hc,
    absorb_constant 8 he,eventually_gt_atTop 0] with n g i np K L m l a b H G x y p hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le hp
  have u := (square (flight P H x m.measurableSet) R p (away T R d) pp).trans (g K m a H x p hp)
  have v := (square (flight P G y l.measurableSet) R p (away T R d) pp).trans (g L l b G y p hp)
  refine (exact_cost pp u v).trans ?_
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right i (Real.sqrt_nonneg _)

end
end CoulombR12.OverlapDetails
