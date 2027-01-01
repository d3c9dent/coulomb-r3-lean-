import CoulombR12.MeasuredDetails.Translate

/-! The unconditioned mass bound, uniform in the radius of the second visit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

def mass (T A C R : ℝ) := A * unitBallVolumeR3^4 * T * R^6 * C^6

open IntervalBackground (volume_closedBall_R3)
theorem large (tn : 0 ≤ T) (rp : 0 ≤ R) (cp : 0 < C) (ap : 0 ≤ A)
    (pp : 0 < p) (qp : 0 < Q)
    {E : Set Sample} {f : Sample → ℝ≥0∞} (mf : Measurable f)
    (hf : ∀ x ∈ E, f x ≤ ENNReal.ofReal (A/(p^3*Q)))
    (box : ∀ x ∈ E, ‖x.1.1‖ ≤ R ∧ ‖x.1.2‖ ≤ R)
    (hs : ∀ x ∈ E, Allowed P H o K d C p q Q x) :
    volume.withDensity f E ≤ ENNReal.ofReal (mass T A C R * Q^2) := by
  let ball := fun r : ℝ => closedBall (0:R3) r
  let Z := (ball R ×ˢ ball R) ×ˢ ((Icc (0:ℝ) T) ×ˢ (ball (C*p) ×ˢ ball (C*Q)))
  have sub : E ⊆ relative ⁻¹' Z := by
    intro x hx
    obtain ⟨a,b⟩ := box x hx
    have u := hs x hx
    exact ⟨⟨mem_closedBall_zero_iff.mpr a,mem_closedBall_zero_iff.mpr b⟩,
      u.time,mem_closedBall_zero_iff.mpr u.shift,mem_closedBall_zero_iff.mpr u.delta⟩
  have l := (measure_mono sub).trans (relative_vol.measure_preimage_le Z)
  refine ((PinDensity.dominated mf hf).trans (mul_le_mul_right l _)).trans_eq ?_
  unfold Z ball mass
  simp only [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,
    volume_closedBall_R3 _ rp,volume_closedBall_R3 _ (mul_pos cp pp).le,
    volume_closedBall_R3 _ (mul_pos cp qp).le]
  repeat rw [← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
  congr 1
  field_simp

end
end CoulombR12.MeasuredDetails
