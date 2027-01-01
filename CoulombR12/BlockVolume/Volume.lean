import CoulombR12.BlockVolume.Lift

/-! Volume bound at a fixed physical clock, retaining the auxiliary time in the output. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run

theorem phase_volume {Y : Set Input} (hs : s ∈ Icc 0 T)
    (g : ∀ x ∈ Y, Admits F s N D p U x) :
    volume Y ≤ volume (closedBall (0:R3) p) * volume U := by
  let : IsLocallyFiniteMeasure (volume : Measure PhasePoint) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure RoughPin) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure Sample) := by rw [Measure.volume_eq_prod];infer_instance
  let : (volume : Measure Sample).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let V := closedBall (0:R3) p ×ˢ U
  have w : volume Y ≤ volume (afterCore F s D ⁻¹' V) := by
    apply KeplerVolume.transfer (before_vol N D)
    intro x hx
    obtain ⟨K,e,start,last,hz,r,i⟩ := g x hx
    let y := left (shift (1/2)) (x.2.1,x.1,x.2.2)
    refine ⟨(y.1,x.1,state K (s+D)),⟨?_,i⟩,?_⟩
    · change K.z (s+D) + -D • K.v (s+D) ∈ closedBall (0:R3) p
      rw [neg_smul,←sub_eq_add_neg]
      exact mem_closedBall_zero_iff.mpr r
    have v := tendsto_run K start last
    rw [add_sub_cancel_left,hz,e] at v
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds v)
  exact w.trans (((after_vol F hs D).measure_preimage_le V).trans_eq
    (by rw [Measure.volume_eq_prod];exact Measure.prod_prod _ _))

end
end CoulombR12.BlockVolume
