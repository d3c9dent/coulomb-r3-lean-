import CoulombR12.BlockCost.Price
import CoulombR12.BlockCost.Numeric

/-! Sum the grid before applying the joint launch-volume estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run
open CoulombR3.Section2.Background
open BlockVolume (Index date targets sliceCost)
open FirstEquality (power power_plus power_le)
variable {θ : ℝ}

def constant (N δ : ℝ) := ENNReal.ofReal 2 * ENNReal.ofReal N * ENNReal.ofReal (N^(-δ))

lemma mass (pr : Price F C A n τ) (band : Band n q h ξ)
    (cap : PinDensity.Capacity F J A C M τ n) (tp : 0 < τ)
    (rp : 0 ≤ ρ) (ru : ρ+τ ≤ 1/12) :
    (∑ i : Index T (step n q h), constant n δ * expense (launchSet F J n q τ ρ C M A)
      n q h τ (date _ _ i)) ≤ power n (-1+2*ρ+7*τ-ξ-δ) := by
  have np := zero_lt_one.trans_le pr.nn
  have pp := PinDensity.scale_pos np band.qp band.hp
  have up := band.pos np
  have w := PinDensity.widths pr.nn band.qp band.qu band.lo (show 0 ≤ ρ+τ by linarith) ru
  let V := launchSet F J n q τ ρ C M A
  have m : MeasurableSet V := measurableSet_toMeasurable ..
  have e : volume V ≤ ENNReal.ofReal ((n:ℝ)^τ*q*wide n (ρ+τ) q^2) := by
    unfold V launchSet targets
    rw [measure_toMeasurable]
    exact cap _ _ band.qp w.1 w.2
  have l := BlockVolume.budget up m T (scaleP n q h * (n:ℝ)^τ)
  rw [←Finset.mul_sum]
  unfold expense
  simp only [div_eq_mul_inv,←Finset.sum_mul,←mul_assoc]
  rw [←div_eq_mul_inv]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr up))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  refine le_trans (mul_le_mul_right (l.trans (mul_le_mul_right e _)) (constant n δ)) ?_
  have un := unitBallVolumeR3_nonneg
  have qp := band.qp
  rw [IntervalBackground.volume_closedBall_R3 _ (by positivity),constant,FirstEquality.power,
    show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num]
  simp only [←ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2)]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (numeric band pr)

end
end CoulombR12.BlockCost
