import CoulombR12.AnchorVolume.Cost

/-! The velocity singularity gives Q squared. All constants and the rough density factor are explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

def unitPrice (B : CoulombR12.IntervalBackground) (W C H : ℝ) :=
  ENNReal.ofReal (B.T - -B.Tbar) * ENNReal.ofReal (257*unitBallVolumeR3*H^2) *
    area W * (ENNReal.ofReal C)^6

def DensityBound (B : CoulombR12.IntervalBackground) (r D : ℝ) (ν₀ : Measure RoughPin) :=
  ∃ m : Measure R3, IsProbabilityMeasure m ∧ ν₀ ≤ ENNReal.ofReal D •
    (((volume : Measure ℝ).restrict (Icc (-B.Tbar) B.T)).prod (m.prod (roughPinVelocityLaw r)))

lemma velocity (B : CoulombR12.IntervalBackground) (hp : 0 < H) (qp : 0 < Q)
    {ν₀ : Measure RoughPin} (ctrl : DensityBound B r D ν₀)
    (rp : 0 < r) :
    ν₀ (smallVelocity (H*Q)) ≤ ENNReal.ofReal D * ENNReal.ofReal (B.T - -B.Tbar) *
      ENNReal.ofReal (257*unitBallVolumeR3*H^2) * ENNReal.ofReal (Q^2) := by
  obtain ⟨m,_,dom⟩ := ctrl
  have v : ν₀ (smallVelocity (H*Q)) ≤ ENNReal.ofReal D * ENNReal.ofReal (B.T - -B.Tbar) *
      ENNReal.ofReal (257 * unitBallVolumeR3 * (H*Q)^2) := by
    apply rough_ordinary_pin_fiber rp ν₀ m dom (smallVelocity_m _)
    intro t _ x
    have eq : {u | (t,x,u) ∈ smallVelocity (H*Q)} = closedBall (0 : R3) (H*Q) := by
      ext u; simp [smallVelocity]
    rw [eq]
    exact roughPinVelocityLaw_ball _ _ (mul_pos hp qp)
  refine v.trans_eq ?_
  rw [mul_pow,←mul_assoc (257*unitBallVolumeR3),ENNReal.ofReal_mul
    (by positivity [IntervalBackground.unitBallVolumeR3_pos] :
      0 ≤ 257*unitBallVolumeR3*H^2)]
  ac_rfl

variable [Fintype I] [∀ j, IsFiniteMeasure (ν j)]

/-- The hypothesis on J is for the projected union, with one fixed y
and one fixed retained pin. The conclusion uses the original configuration
measure, with no compact restriction imposed on the integration domain. -/
theorem payment (h : IsCompact E) (mg : Measurable g) (cn : 0 ≤ C)
    (bp : 0 < b) (l : Localization i E W (H*Q) C b)
    (price : Sections i ν E b W (H*Q) g J)
    (hp : 0 < H) (qp : 0 < Q)
    (ctrl : DensityBound B r D (ν i)) (rp : 0 < r) :
    ∃ f : Config I → ℝ≥0∞, Measurable f ∧
      (∀ q z, (q,z) ∈ E → ∀ v : ℝ≥0∞, (∀ y, ‖y-z‖ ≤ b → v ≤ g (q.1,y)) → v ≤ f q) ∧
      (∫⁻ q, f q ∂(Measure.pi ν).prod volume) ≤
        unitPrice B W C H * ENNReal.ofReal D * ENNReal.ofReal (Q^2) * J := by
  refine ⟨_,average_m h mg b,fun _ _ live _ h₀ => dominate bp live h₀,?_⟩
  refine (cost h mg cn bp l price (velocity B hp qp ctrl rp)).trans_eq ?_
  unfold unitPrice
  ac_rfl

end
end CoulombR12.AnchorVolume
