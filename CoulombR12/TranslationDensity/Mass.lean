import CoulombR12.TranslationDensity.Density

/-! Uniform total mass, with no launch, return, or second-radius restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.TranslationDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 MeasuredDetails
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

open IntervalBackground (volume_closedBall_R3)
theorem total (tn : 0 ≤ T) (rp : 0 ≤ R) (cp : 0 < C) (ap : 0 ≤ A)
    (pp : 0 < p) (qp : 0 < Q) :
    volume.withDensity (density T R A C p Q) univ ≤
      ENNReal.ofReal (mass T A C R * Q^2) := by
  rw [apply,univ_inter]
  let ball := fun r : ℝ => closedBall (0:R3) r
  let Z := (ball R ×ˢ ball R) ×ˢ ((Icc (0:ℝ) T) ×ˢ (ball (C*p) ×ˢ ball (C*Q)))
  have sub : box T R C p Q ⊆ relative ⁻¹' Z := by
    rintro x ⟨⟨u,v,_⟩,a,b,c⟩
    rw [norm_sub_rev] at c
    exact ⟨⟨mem_closedBall_zero_iff.mpr u,mem_closedBall_zero_iff.mpr v⟩,
      a,mem_closedBall_zero_iff.mpr b,mem_closedBall_zero_iff.mpr c⟩
  have l := (measure_mono sub).trans (relative_vol.measure_preimage_le Z)
  refine (mul_le_mul_right l _).trans_eq ?_
  unfold Z ball mass
  simp only [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero,
    volume_closedBall_R3 _ rp,volume_closedBall_R3 _ (mul_pos cp pp).le,
    volume_closedBall_R3 _ (mul_pos cp qp).le]
  repeat rw [← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
  congr 1
  field_simp

end
end CoulombR12.TranslationDensity
