import CoulombR12.ShortTwo.Joint

/-! Only the slower edge uses a speed hypothesis, and only between the two times. -/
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

def Supports (A : FlowData a T) (J : Set ℝ) (X Z : ℝ → PhasePoint)
    (C p q p' q' : ℝ) (f : ℝ → ℝ → PhasePoint → ℝ≥0∞) :=
  ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≠ 0 →
    checkHit C p q X (free A z) t ∧ checkHit C p' q' (free A z) Z t'

def Slow (A : FlowData a T) (J : Set ℝ) (Z : ℝ → PhasePoint)
    (C q : ℝ) (f : ℝ → ℝ → PhasePoint → ℝ≥0∞) :=
  Moving a T Z ∧ ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≠ 0 →
    Travels C q (free A z) Z t t'

def reverse (f : ℝ → ℝ → PhasePoint → ℝ≥0∞) := fun t t' => f t' t

lemma swap (ht : checkHit C p q X Y t) : checkHit C p q Y X t := by
  unfold checkHit
  rw [norm_sub_rev (Y t).1,norm_sub_rev (Y t).2]
  exact ht

lemma Supports.symm (u : Supports A J X Z C p q p' q' f) :
    Supports A J Z X C p' q' p q (reverse f) := by
  intro t ht t' ht' z h
  obtain ⟨x,y⟩ := u t' ht' t ht z h
  exact ⟨swap y,swap x⟩

variable (rg : Ranges p q p' q') (cp : 0 < C) (pn : 1 ≤ N) (mp : 0 ≤ μ)
    (mj : MeasurableSet J) (sub : J ⊆ Icc (-a) T) (sh : Short A.field J)
    (mf : ∀ t t', Measurable (f t t'))
    (top : ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≤ ENNReal.ofReal (weightPair p q p' q'))
    (seen : Supports A J X Z C p q p' q' f)

include rg cp pn mp mj sub sh mf top seen in
theorem right (pay : base μ N ≤ p'*q') (smaller : q' ≤ q)
    (use₁ : Slow A J Z C q' f) :
    (∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, f t t' z) ≤
      ENNReal.ofReal (kernelFactor (2*C)*min q q') *
        peak J (thin μ N) (max (max p p') (thick μ N)) X Z := by
  have cut := cutoffs pn mp
  rw [min_eq_right smaller,max_comm (max p p')]
  refine joint (preserves A) sh rg (speed_scale cut rg pay smaller) cp cut.pos mj sub mf top ?_
  intro t ht t' ht' z h
  obtain ⟨x,y⟩ := seen _ ht _ ht' z h
  exact ⟨x,y,drift_of (Residence.free (Monitor.clock A) A.field z) ⟨use₁.1.1,use₁.1.2⟩
    (sub ht) (sub ht') (use₁.2 _ ht _ ht' z h)⟩

end
end CoulombR12.ShortTwo
