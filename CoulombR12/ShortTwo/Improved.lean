import CoulombR12.ShortTwo.Slower

/-! R12 l:improvedtwo with either ordering of the speeds, for a general joint nonnegative integrand. -/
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
open TwoChords.Residence (base thick thin Moves)
variable {μ : ℝ}

variable (rg : Ranges p q p' q') (cp : 0 < C) (pn : 1 ≤ N) (mp : 0 ≤ μ)
    (mj : MeasurableSet J) (sub : J ⊆ Icc (-a) T) (sh : Short A.field J)
    (mf : ∀ t t', Measurable (f t t'))
    (top : ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≤ ENNReal.ofReal (weightPair p q p' q'))
    (seen : Supports A J X Z C p q p' q' f)

include rg cp pn mp mj sub sh mf top seen in
theorem lemma_improvedtwo
    (mf₂ : Measurable (fun tt : ℝ × ℝ => ∫⁻ z, f tt.1 tt.2 z))
    (slower : (q' ≤ q ∧ base μ N ≤ p'*q' ∧ Slow A J Z C q' f) ∨
      (q ≤ q' ∧ base μ N ≤ p*q ∧ Slow A J X C q (reverse f))) :
    (∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, f t t' z) ≤
      ENNReal.ofReal (kernelFactor (2*C)*min q q') *
        peak J (thin μ N) (max (max p p') (thick μ N)) X Z := by
  rcases slower with ⟨q₁,pl,st⟩|⟨q₁,pl,st⟩
  · exact right rg cp pn mp mj sub sh mf top seen pl q₁ st
  have rev : Ranges p' q' p q := ⟨rg.rad',rg.rad,rg.sp',rg.sp,rg.top',rg.top⟩
  have top' (t) (ht : t ∈ J) (t') (ht' : t' ∈ J) (z) :
      reverse f t t' z ≤ ENNReal.ofReal (weightPair p' q' p q) := by
    unfold weightPair; rw [mul_comm ((p'^3*q')⁻¹)]
    exact top t' ht' t ht z
  have h := right rev cp pn mp mj sub sh (fun t t' => mf t' t) top' seen.symm pl q₁ st
  rw [lintegral_lintegral_swap mf₂.aemeasurable,min_comm q q',max_comm p p',peak,BTest_comm]
  exact h

end
end CoulombR12.ShortTwo
