import CoulombR12.ArmsDetails.Boxes

/-! The leaf rule and the common-interval two-long-arm integral. They use phase volume, including the same short time set in both weighted square estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (cp : 0 < C) (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)

def factor (C : ℝ) := max (unitBallVolumeR3^2 * C^6) (C_WB2 C)

lemma factor_nonneg (C : ℝ) : 0 ≤ factor C :=
  le_trans (by positivity : 0 ≤ unitBallVolumeR3^2 * C^6) (le_max_left ..)

include vol mj sub cp pp qp qu mx in
theorem leaf :
    ∫⁻ z, W J C p q X (path B L z) ≤ ENNReal.ofReal (factor C) * volume J := by
  refine (ShortTwo.volume_Wone vol mj sub cp pp qp mx.fst mx.snd).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ qp.le qu)).trans (le_max_left ..)

include vol localJ mj sub cp bp pp qp mx my in
lemma square (a : 0 < δ) :
    (∫⁻ z, W J C p q X (path B L z) * peak J b δ (path B L z) Y ^ 2) ≤
      ENNReal.ofReal (C_WB2 C / b^2) * volume J :=
  ShortTwo.volume_WB2 vol localJ mj sub cp bp a pp qp mx.fst mx.snd my.fst

include vol localJ mj sub cp bp pp qp mx my mz in
theorem arms (a : 0 < δ) (v : 0 < ξ) :
    (∫⁻ z, W J C p q X (path B L z) * peak J b δ (path B L z) Y *
      peak J b ξ (path B L z) Z) ≤ ENNReal.ofReal (C_WB2 C / b^2) * volume J :=
  cauchy (box_meas _ _ _ _ _ _ mx) (peak_meas _ _ _ _ _ my) (peak_meas _ _ _ _ _ mz)
    (square vol localJ mj sub cp bp pp qp mx my a)
    (square vol localJ mj sub cp bp pp qp mx mz v)

end
end CoulombR12.ArmsDetails
