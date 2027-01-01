import CoulombR12.ShortTwo.Collapse

/-! Normalized two-edge integration for separated time factors on the same short set. -/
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

variable (cut : Cutoffs b β R) (rg : Ranges p q p' q')
    (rad : Radius b R p q p' q' r σ δ γ) (cp : 0 < C)

variable {F G₁ : PhasePoint → ℝ → ℝ≥0∞}
    (mF : Measurable (uncurry F)) (mG : Measurable (uncurry G₁))
    (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (top : ∀ z t t', F z t * G₁ z t' ≤ ENNReal.ofReal (weightPair p q p' q'))
    (seen : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' σ X (path B L z) Z t t')

variable (hb : 0 < b)
include rg rad cp hb mF mG mj sub top seen vol localJ in
lemma path_bound :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C) * γ) * peak J b δ X Z := by
  rw [mark_swap mF mG]
  refine ShortTwo.collapse vol localJ (by positivity : 0 < 2*C) rg.rad rg.rad' rad.time rg.sp rg.sp' rad.speed hb
    rad.wide rad.price rad.gain.le mj sub (fun t t' =>
      (mF.comp (measurable_id.prodMk (measurable_const (a:=t)))).mul
        (mG.comp (measurable_id.prodMk (measurable_const (a:=t'))))) ?_
  intro t ht t' ht'
  exact bound_of_pinned rg rad cp (fun z => top z t t') (fun z h =>
    seen z _ ht _ ht' (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))

include cut rg cp mF mG mj sub top vol localJ

lemma joined (pay : β ≤ p*q ∨ β ≤ p'*q')
    (use₁ : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' 1 X (path B L z) Z t t') :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C)) * peak J b (scale R p q p' q') X Z := by
  simpa only [mul_one] using ShortTwo.path_bound vol localJ rg (base_scale cut rg pay) cp mF mG mj sub top use₁ cut.pos

/-- l:improvedtwo. The smaller speed is on the second edge.
The two times may be interchanged. The bound already includes the enlargement to B₃. -/
theorem improvedtwo (pay : β ≤ p'*q') (smaller : q' ≤ q)
    (use₁ : ∀ z, ∀ t ∈ J, ∀ t' ∈ J, F z t ≠ 0 → G₁ z t' ≠ 0 →
      Pinned C p q p' q' q' X (path B L z) Z t t') :
    (∫⁻ z, (∫⁻ t in J, F z t) * (∫⁻ t' in J, G₁ z t')) ≤
      ENNReal.ofReal (kernelFactor (2*C)*min q q') * peak J b (sharp R p p') X Z := by
  rw [min_eq_right smaller]
  exact ShortTwo.path_bound vol localJ rg (speed_scale cut rg pay smaller) cp mF mG mj sub top use₁ cut.pos

end
end CoulombR12.ShortTwo
