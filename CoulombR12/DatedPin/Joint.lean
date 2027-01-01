import CoulombR12.DatedPin.Chart
import CoulombR12.MarkPins.Separate

/-! Outer volume of a joint projection after dropping the spatial displacement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section3.TreeVolume (Control)
open CoulombR3.Section2.Background
variable {ν : Measure RoughPin} {A C D M r : ℝ} {U : Set (PhasePoint × RoughPin)} {S : Set Pin}

def drop (e : PhasePoint × RoughPin) : Pin := (e.1,MarkPins.projection e.2)

theorem lift_project (e : Control A T C M D ν) (cp : 0 < C) [SFinite ν]
    (m : MeasurableSet S) (h : MapsTo drop U S) :
    (volume.prod ν) U ≤ ENNReal.ofReal D * (volume.prod (volume.prod (roughPinVelocityLaw C))) S := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  have f : Measurable drop := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  apply (measure_mono (show U ⊆ drop ⁻¹' S from h)).trans
  rw [Measure.prod_apply (m.preimage f),Measure.prod_apply m,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  exact MarkPins.project e cp (S:=Prod.mk z ⁻¹' S) (fun _ i => i)

theorem outer (cp : 0 < C) (rp : 0 < r) (m : MeasurableSet S) :
    (volume.prod (volume.prod (roughPinVelocityLaw C)))
      (S ∩ {e | r < ‖e.2.2‖}) ≤ ENNReal.ofReal r⁻¹ * volume S := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  have k : MeasurableSet {e : Pin | r < ‖e.2.2‖} :=
    measurableSet_lt measurable_const measurable_snd.snd.norm
  rw [Measure.prod_apply (m.inter k),show (volume : Measure Pin) = volume.prod (volume : Measure Launch) from rfl,Measure.prod_apply m,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  have f : Measurable (Prod.mk z : Launch → Pin) := measurable_const.prodMk measurable_id
  rw [Measure.prod_apply ((m.inter k).preimage f),show (volume : Measure Launch) = volume.prod (volume : Measure R3) from rfl,
    Measure.prod_apply (m.preimage f),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  have l : Prod.mk t ⁻¹' (Prod.mk z ⁻¹' (S ∩ {e : Pin | r < ‖e.2.2‖})) =
      (Prod.mk t ⁻¹' (Prod.mk z ⁻¹' S)) \ closedBall (0:R3) r := by
    ext v; simp
  rw [l]
  exact LaunchTest.velocity_outer _ rp ((m.preimage f).preimage (measurable_const.prodMk measurable_id))

theorem weight (e : Control A T C M D ν) (cp : 0 < C) [SFinite ν]
    (rp : 0 < r) (h : MapsTo drop U S) (v : ∀ y ∈ U, r < ‖y.2.2.2‖) :
    (volume.prod ν) U ≤ ENNReal.ofReal D * (ENNReal.ofReal r⁻¹ * volume S) := by
  let V := toMeasurable volume S
  have m : MeasurableSet V := measurableSet_toMeasurable ..
  have k : MeasurableSet {y : Pin | r < ‖y.2.2‖} :=
    measurableSet_lt measurable_const measurable_snd.snd.norm
  apply (lift_project e cp (m.inter k) (U:=U) (fun y i =>
    ⟨subset_toMeasurable volume S (h i),v y i⟩)).trans
  rw [← measure_toMeasurable (μ:=volume) S]
  exact mul_le_mul_right (outer cp rp m) _

end
end CoulombR12.DatedPin
