import CoulombR12.ShortTwo.Density

/-! Integration of the two observation times in a short set, as in ATG DoublePair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortTwo
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' : ℝ} {L₀ : ℝ≥0∞} {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
    {x₀ v₀ : R3} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (cp : 0 < C) (hp : 0 < p) (hp' : 0 < p') (hr : 0 < r)
    (hq : 0 < q) (hq' : 0 < q') (hs : 0 < σ) (hb : 0 < b)
    (hit : PairHit B L E X Z C p p' r t t')
    (mt : t ∈ Kick.span B) (mt' : t' ∈ Kick.span B)

variable (big : r*σ ≤ δ) (fee : b*δ ≤ γ*(q*q'*r^2)) (gp : 0 ≤ γ)
    (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (mf : ∀ t t', Measurable (f t t'))
    (bd : ∀ t ∈ J, ∀ t' ∈ J, PairBound B L X Z C p q p' q' r σ t t' (f t t'))

include cp hp hp' hr hq hq' hs hb big fee gp mj sub mf bd vol localJ in
theorem collapse :
    (∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, f t t' z) ≤
      ENNReal.ofReal (kernelFactor C * γ) * peak J b δ X Z := by
  have nn := kn cp
  have dp := (mul_pos hr hs).trans_le big
  rw [peak,BTest,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' mj
  intro t ht
  have v := differ_nn X Z t
  have y : 0 < r + difference X Z t / σ := by positivity
  let k := fun t' => ENNReal.ofReal (((r+difference X Z t/σ+|t-t'|)^3)⁻¹)
  have a₁ : (∫⁻ t' in J, ∫⁻ z, f t t' z) ≤ ∫⁻ t' in J,
      ENNReal.ofReal (kernelFactor C/(q*q')) * k t' :=
    setLIntegral_mono' mj (fun t' ht' =>
      ShortTwo.pair_density vol cp hp hp' hr hq hq' hs (sub ht) (sub ht') (localJ _ ht _ ht') (mf _ _) (bd _ ht _ ht'))
  refine a₁.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have a₂ : (∫⁻ t' in J, k t') ≤ ENNReal.ofReal (((r+difference X Z t/σ)^2)⁻¹) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_inv_add_abs_pow_three_le y t)
  refine (mul_le_mul' le_rfl a₂).trans ?_
  change _ ≤ _ * (_ * ENNReal.ofReal (((δ+difference X Z t)^2)⁻¹))
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert mul_le_mul_of_nonneg_left (enlarge hr hq hq' hs hb big fee gp v) nn using 1 <;> ring

end
end CoulombR12.ShortTwo
