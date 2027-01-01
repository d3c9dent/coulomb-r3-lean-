import CoulombR12.TwoDetails.Lift
import CoulombR12.ShortTwo.Density

/-! The exact smaller-speed minimum at two fixed times. The inverse cube is taken in the extended nonnegative reals so that its diagonal value is infinity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

variable {B : ExtendedBackground} {V : RoughSpatialField} {p' q' t' : ℝ}
    {f : PhasePoint → ℝ≥0∞}

lemma decay (lp : 0 < ℓ) (vp : 0 < ψ) (d : 0 ≤ x) :
    ENNReal.ofReal (((ℓ/ψ+x/ψ+|t-t'|)^3)⁻¹) ≤
      min (ENNReal.ofReal ((ψ/ℓ)^3)) ((ENNReal.ofReal |t-t'| ^ 3)⁻¹) := by
  have y := div_pos lp vp
  have z : 0 ≤ x/ψ := by positivity
  apply le_min
  · apply ENNReal.ofReal_le_ofReal
    rw [←inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [←one_div,div_le_div_iff₀ (by positivity) lp]
    have a := mul_le_mul_of_nonneg_left
      (show ℓ/ψ ≤ ℓ/ψ+x/ψ+|t-t'| by linarith [abs_nonneg (t-t')]) vp.le
    simpa [mul_div_cancel₀ _ vp.ne'] using a
  by_cases eq : t = t'
  · simp [eq]
  have h := abs_pos.mpr (sub_ne_zero.mpr eq)
  rw [←ENNReal.ofReal_pow h.le,←ENNReal.ofReal_inv_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←one_div,←one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ h.le (le_add_of_nonneg_left (by positivity)) _)

theorem two_dates (vol : ShortTwo.Preserves B V) (cp : 0 < C) (hp : 0 < p) (hp' : 0 < p')
    (lp : 0 < ℓ) (hq : 0 < q) (hq' : 0 < q') (vp : 0 < ψ)
    (mt : t ∈ TreeVolume.Kick.span B) (mt' : t' ∈ TreeVolume.Kick.span B)
    (lag : |t-t'| ≤ Local.localTime V.lip) (mf : Measurable f)
    (h : PairBound B V X Z C p q p' q' (ℓ/ψ) ψ t t' f) :
    ∫⁻ y, f y ≤ ENNReal.ofReal (kernelFactor C/(q*q')) *
      min (ENNReal.ofReal ((ψ/ℓ)^3)) ((ENNReal.ofReal |t-t'| ^ 3)⁻¹) :=
  (ShortTwo.pair_density vol cp hp hp' (div_pos lp vp) hq hq' vp mt mt' lag mf h).trans
    (mul_le_mul' le_rfl (decay lp vp (differ_nn ..)))

end
end CoulombR12.TwoDetails
