import CoulombR12.BlockCost.Scale

/-! Cancellation of the block density, the ball radius, and the time-step denominator. -/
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

variable (band : Band N q h ξ) (pr : Price F C A N τ)
    (tp : 0 < τ) (l : 5*τ ≤ ξ) (ap : 0 < A) (rp : 0 ≤ ρ) (ru : ρ+τ ≤ 1/12)

lemma square (np : 0 < N) (qp : 0 < q) (hp : 0 < h) :
    scaleP N q h ^ 2 = 1/(N*q*h) := by
  rw [scaleP,div_pow,Real.sq_sqrt hp.le,Passages.radius_sq np qp]
  field_simp

include band pr in
lemma numeric :
    2*N*N^(-δ) * (2*(unitBallVolumeR3*(scaleP N q h*N^τ)^3) *
      (N^τ*q*wide N (ρ+τ) q ^ 2)) ≤
        N^(-1+2*ρ+7*τ-ξ-δ) * step N q h := by
  have np := zero_lt_one.trans_le pr.nn
  have qp := band.qp
  have hp := band.hp
  have pp := PinDensity.scale_pos np qp hp
  have y := pr.cost
  have k : 4*unitBallVolumeR3*N^ξ ≤ N^τ*h := by
    have b := mul_le_mul_of_nonneg_left band.height unitBallVolumeR3_nonneg
    have c := mul_le_mul_of_nonneg_right y hp.le
    linarith only [b,c]
  rw [Initial.wide_sq np qp,mul_pow,show scaleP N q h ^ 3 =
    scaleP N q h * (scaleP N q h ^ 2) by ring,square np qp hp,step]
  have eq : N^(-1+2*ρ+7*τ-ξ-δ) =
      N^(-δ)*N^(-1+2*(ρ+τ))*(N^τ)^4*N^τ/N^ξ := by
    rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np,
      ←Real.rpow_add np,←Real.rpow_sub np]
    congr 1
    push_cast
    ring
  rw [eq]
  field_simp
  linarith only [k]

end
end CoulombR12.BlockCost
