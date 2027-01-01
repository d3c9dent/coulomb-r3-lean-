import CoulombR12.ArmsDetails.Walk
import CoulombR12.ShortTwo.Joint

/-! Collapse a path of arbitrary positive internal length with the last two actual time tests kept jointly. Every path with at least three edges has a radius-one bound. -/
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

abbrev Tests := Line → ℝ → ℝ → PhasePoint → ℝ≥0∞

/-- The two innermost times may be subject to a joint restriction.
No product decomposition of that restriction is required. -/
structure Pair (B : ExtendedBackground) (L : RoughSpatialField)
    (J : Set ℝ) (C p q p' q' σ : ℝ) (Z : Line) (f : Tests) : Prop where
  meas : ∀ Y : Line, Measurable Y → ∀ t t', Measurable (f Y t t')
  top : ∀ Y : Line, Measurable Y → ∀ t ∈ J, ∀ t' ∈ J, ∀ z,
    f Y t t' z ≤ ENNReal.ofReal (weightPair p q p' q')
  tests : ∀ Y : Line, Measurable Y → ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f Y t t' z ≠ 0 →
    Pinned C p q p' q' σ Y (path B L z) Z t t'

def last (J : Set ℝ) (f : Tests) (X : Line) :=
  ∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, f X t t' z

def price (C γ : ℝ) := ENNReal.ofReal (kernelFactor (2*C) * γ)

variable {f : Tests} (obs : Pair B L J C p q p' q' σ Z f)
    (rg : Ranges p q p' q') (rad : Radius b R p q p' q' r σ δ γ)

include vol localJ mj sub cp bp obs rg rad mx in
theorem pair :
    last J f X ≤ price C γ * peak J b δ X Z :=
  ShortTwo.joint vol localJ rg rad cp bp mj sub (obs.meas X mx) (obs.top X mx) (obs.tests X mx)

include vol localJ mj sub cp bp obs rg rad mx mz in
theorem long (e : Edge) (l : List Edge) :
    chain B L J C (last J f) (e::l) X ≤
      step C J ^ l.length * price C γ * (ENNReal.ofReal (factor C / b) * volume J) :=
  extend vol localJ mj sub cp bp mx mz
    (fun _ u => pair vol localJ mj sub cp bp u obs rg rad)
      ((mul_pos rad.time rad.speed).trans_le rad.wide) e l

include vol localJ mj sub cp bp obs rg rad mx mz in
theorem long_one (e : Edge) (l : List Edge) (d : ∀ t ∈ J, ‖(X t).1-(Z t).1‖ ≤ K) :
    chain B L J C (last J f) (e::l) X ≤
      step C J ^ l.length * price C γ * (ENNReal.ofReal (factor C*(1+K)^2) * peak J b 1 X Z) :=
  (long vol localJ mj sub cp bp mx mz obs rg rad e l).trans
    (mul_le_mul' le_rfl (unit_price bp (factor_nonneg C) d mj))

end
end CoulombR12.ArmsDetails
