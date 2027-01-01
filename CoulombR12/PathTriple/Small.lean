import CoulombR12.PathTriple.Cluster

/-! Pay the very short three-edge contribution even when the two fixed endpoints coincide. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathTriple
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
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}

variable (F : FlowData a T) (i j k : Bin n C) (x w : PhasePoint)

open PairIntegral (unit unit_nn)

def localCost (F : FlowData a T) (C : ℝ) := 8*constant F C*unit C

lemma localCost_nn (F : FlowData a T) (cp : 1 ≤ C) : 0 ≤ localCost F C := by
  unfold localCost
  positivity [FreeDwell.constant_pos F (zero_lt_one.trans_le cp),unit_nn C]

lemma compute (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (fi : fine i) :
    amount F i j * (unit C*(4*gap n)) * (T- -a) ≤ localCost F C * pay n := by
  have h := FreeDwell.constant_pos F (zero_lt_one.trans_le cp)
  have l := (LaunchPrice.positive (zero_lt_one.trans_le n₁)).2.2.2.1
  have r := unit_nn C
  have y := amount_nn F i j cp
  have w := LaunchPrice.strip i j n₁ fi.1
  have u := mul_le_mul_of_nonneg_left (PairIntegral.too_close n₁).2
    (show 0 ≤ (j.p⁻¹)^2*j.q/i.q by positivity [i.qp,j.qp])
  refine (mul_le_mul_of_nonneg_left (show T- -a ≤ 2 by linarith [F.haT,F.hT])
    (by positivity)).trans ?_
  exact (le_of_eq (by unfold amount localCost;ring)).trans
    (mul_le_mul_of_nonneg_left (u.trans w) (localCost_nn F cp))

theorem cluster_bound (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (fi : fine i) :
    total (Icc (-a) T) (cluster F i j k x w) ≤ ENNReal.ofReal (localCost F C * pay n) := by
  have h : Measurable (uncurry fun z s => ENNReal.ofReal (amount F i j) * arc F k w z s) :=
    measurable_const.mul (arc_m F k w)
  have a₀ := amount_nn F i j cp
  have g := (LaunchPrice.positive (zero_lt_one.trans_le n₁)).2.2.2.1
  have v := unit_nn C
  refine (lintegral_mono (cluster_phase F i j k x w cp)).trans ?_
  rw [lintegral_lintegral_swap (f:=fun z s => ENNReal.ofReal (amount F i j) * arc F k w z s)
    h.aemeasurable]
  simp_rw [lintegral_const_mul' _ (fun z => arc F k w z _) ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono measurable_const (fun s _ =>
    mul_le_mul_right (arc_price F k w (zero_le_one.trans cp) s) (ENNReal.ofReal (amount F i j)))).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,←ENNReal.ofReal_mul a₀,←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (compute F i j n₁ cp fi)

end
end CoulombR12.PathTriple
