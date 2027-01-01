import CoulombR12.ElasticVolume.Chart

/-! The positive-date scattering variables cost a single three-dimensional ball in addition to the outgoing seed volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Background
open TreeVolume (pre)
open KeplerVolume (Sample before before_vol left right shift drift return_vol shift_vol group group_vol
  unshear state tendsto_run transfer clock)
open Returns (Seed Threshold Weights)
open DatedPin (Pin)
variable {a T s t N p r d R q τ h α M : ℝ} {n : ℕ}
    {F : FlowData a T} {D : ℝ → ℝ} {Y : Set Sample} {U : Set Seed} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
attribute [local irreducible] Density.move KeplerVolume.run

theorem phase_volume (d : Measurable D) (g : ∀ x ∈ Y, Admits N D r U x) :
    volume Y ≤ volume (closedBall (0:R3) r) * volume U := by
  let : IsLocallyFiniteMeasure (volume : Measure PhasePoint) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure RoughPin) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure Sample) := by rw [Measure.volume_eq_prod];infer_instance
  let : (volume : Measure Sample).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let V := closedBall (0:R3) r ×ˢ U
  have w : volume Y ≤ volume (afterCore D ⁻¹' V) := by
    apply KeplerVolume.transfer (before_vol N d)
    intro x hx
    obtain ⟨K,e,hs,ht,hz,p,i⟩ := g x hx
    let y := left (shift (1/2)) (unshear x)
    let t := x.2.1+D x.2.1
    refine ⟨(y.1,y.2.1,state K t),⟨?_,i⟩,?_⟩
    · change K.z t + -D x.2.1 • K.v t ∈ closedBall (0:R3) r
      rw [neg_smul,←sub_eq_add_neg]
      exact mem_closedBall_zero_iff.mpr p
    have v := tendsto_run K hs ht
    rw [add_sub_cancel_left,hz,e] at v
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds v)
  exact w.trans (((after_vol d).measure_preimage_le V).trans_eq
    (by rw [Measure.volume_eq_prod];exact Measure.prod_prod _ _))

end
end CoulombR12.ElasticVolume
