import CoulombR12.BlockVolume.Grid

/-! Block time mesh at the actual minimum distance scale and speed band. -/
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

def step (N q h : ℝ) := scaleP N q h / q

structure Band (N q h ξ : ℝ) : Prop where
  qp : 0 < q
  qu : q ≤ 1
  lo : N^(-(1/3:ℝ)) ≤ 2*q
  hp : 0 < h
  height : N^ξ ≤ 2*h

structure Price (F : FlowData a T) (C A N τ : ℝ) : Prop where
  nn : 1 ≤ N
  big : 4 ≤ N^τ
  room : 4/A ≤ N^τ
  factor : DatedPin.factor F C 1 ≤ N^τ
  cost : 8*unitBallVolumeR3 ≤ N^τ

theorem price (F : FlowData a T) (C A : ℝ) (tp : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, Price F C A N τ := by
  have l := tendsto_rpow_atTop tp
  filter_upwards [eventually_ge_atTop (1:ℝ),l.eventually_ge_atTop 4,
    l.eventually_ge_atTop (4/A),l.eventually_ge_atTop (DatedPin.factor F C 1),
    l.eventually_ge_atTop (8*unitBallVolumeR3)] with N a b c d e
  exact ⟨a,b,c,d,e⟩

variable (band : Band N q h ξ) (pr : Price F C A N τ)
include band in
lemma Band.pos (np : 0 < N) : 0 < step N q h :=
  div_pos (PinDensity.scale_pos np band.qp band.hp) band.qp

include band in
lemma Band.length (np : 0 < N) : radius N q ≤ 4*q := by
  have l := Passages.Angles.cube (ν:=0) np (by simpa using band.lo : N^(-(1/3:ℝ)+0) ≤ 2*q)
  rw [mul_zero,Real.rpow_zero,mul_pow] at l
  have q₀ := band.qp
  apply le_of_sq_le_sq _ (by positivity)
  rw [Passages.radius_sq np q₀,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [l,mul_pos np (pow_pos q₀ 3)]

include band pr in
lemma Band.tall (tp : 0 < τ) (l : 5*τ ≤ ξ) : N^τ ≤ Real.sqrt h := by
  have nn := pr.nn
  have np := zero_lt_one.trans_le nn
  have k := (Real.rpow_le_rpow_of_exponent_le nn (by linarith : τ+2*τ ≤ ξ)).trans band.height
  rw [Real.rpow_add np,mul_comm (2:ℝ),Real.rpow_mul np.le,Real.rpow_two] at k
  apply Real.le_sqrt_of_sq_le
  nlinarith only [k,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ N^τ by linarith [pr.big])
    (sq_nonneg (N^τ))]

end
end CoulombR12.BlockCost
