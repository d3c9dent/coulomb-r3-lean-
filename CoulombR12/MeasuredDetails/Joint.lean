import CoulombR12.MeasuredDetails.Ready
import CoulombR12.MeasuredDetails.Visit

/-! Cancel the translation volume and the second duration with the measured density. -/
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

open OrdinaryCost (nearby)
variable {S : Threshold W (Initial.law F.extended)}

theorem formula (p₁ : 0 < p) (p₂ : 0 < q) (qp : 0 < Q) (H : Force T) :
    (1/(p^3*Q))*(Q/q)*p^3*q^3*(1+H.cost/q)^((3:ℝ)/2) =
      q^2 * multiplier H q := by
  unfold multiplier
  field_simp

/-- Arbitrary projection of admissible launches, with a density on absolute
velocities. There is no lower cutoff on the first radius. -/
theorem translated (b : Ready F S d C B (growth F.toDensity*(1+C)) τ δ J n)
    (cp : 0 < C) (ap : 0 ≤ A) (pp : 0 < p) (bp : p ≤ B)
    (qp : 0 < Q) (pq : p ≤ C*Q) (qq : q ≤ C*Q) (ql : (n:ℝ)^(-δ) ≤ q)
    (iu : H.cost ≤ J) (imp : H.cost ≤ C*Q)
    {E : Set Sample} {f : Sample → ℝ≥0∞} (mf : Measurable f)
    (hf : ∀ x ∈ E, f x ≤ ENNReal.ofReal (A/(p^3*Q)))
    (hs : ∀ x ∈ E, Allowed F.toDensity H o (nearby F S τ n) d C p q Q x) :
    volume.withDensity f E ≤ ENNReal.ofReal
      (A * (2*unitBallVolumeR3*C) * (n:ℝ)^τ * q^2 * (1+H.cost/q)^((3:ℝ)/2)) := by
  have u := upper (E:=relative '' E) (o:=o) b iu pp bp ql qq
    (by rintro _ ⟨y,hy,rfl⟩; exact test_pin (hs y hy) cp qp pq imp)
  have i : volume E ≤ volume (relative '' E) :=
    (measure_mono (subset_preimage_image relative E)).trans (relative_vol.measure_preimage_le _)
  refine ((PinDensity.dominated mf hf).trans (mul_le_mul_right (i.trans u) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold multiplier
  congr 1
  field_simp

end
end CoulombR12.MeasuredDetails
