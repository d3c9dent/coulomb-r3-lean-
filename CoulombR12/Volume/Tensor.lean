import CoulombR3.Section3.VolumePack

/-! Tonelli for mixed time laws. Each time reference can be Lebesgue or a unit atom. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open TreeVolume (Config integrate chargePins pack pack_measurable charged density_pi
  measurable_tensor)
variable {n : ℕ} {I : Type} [Fintype I]

def law (μ₀ : I → Measure ℝ) (d : I → RoughPin → ℝ≥0∞) (i : I) :=
  ((μ₀ i).prod (volume : Measure PhasePoint)).withDensity (d i)

variable (μ₀ : I → Measure ℝ) [∀ i, SigmaFinite (μ₀ i)]

theorem split_pins {F : Config I → ℝ≥0∞} (f : Measurable F) :
    (∫⁻ y, F y ∂((Measure.pi fun i => (μ₀ i).prod (volume : Measure PhasePoint)).prod volume)) =
      ∫⁻ t, ∫⁻ z, F (pack t z) ∂(volume.prod volume) ∂Measure.pi μ₀ := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ PhasePoint I
  have h : MeasurePreserving e.symm ((Measure.pi μ₀).prod volume)
      (Measure.pi fun i => (μ₀ i).prod (volume : Measure PhasePoint)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ PhasePoint I μ₀
      (fun _ => volume)).symm e
  let g := fun x : I → RoughPin => ∫⁻ a, F (x,a)
  have m : Measurable g := f.lintegral_prod_right'
  have eq : (∫⁻ z, g z ∂(Measure.pi fun i => (μ₀ i).prod (volume : Measure PhasePoint))) = _ := (h.lintegral_comp m).symm
  rw [lintegral_prod F f.aemeasurable]
  apply eq.trans
  have : ∀ _ : I, SigmaFinite (volume : Measure PhasePoint) := fun _ => by infer_instance
  apply (lintegral_prod (μ:=Measure.pi μ₀) (ν:=Measure.pi fun _ : I => (volume : Measure PhasePoint)) (fun z => g (e.symm z)) (m.comp e.symm.measurable).aemeasurable).trans
  apply lintegral_congr
  intro t
  have r : Measurable (pack t) := pack_measurable.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod (fun z => F (pack t z)) (f.comp r).aemeasurable]
  rfl

theorem separate {d : I → RoughPin → ℝ≥0∞} (m : ∀ i, Measurable (d i))
    (fin : ∀ i y, d i y ≠ ⊤) {F : Config I → ℝ≥0∞} (f : Measurable F) :
    integrate (law μ₀ d) F =
    ∫⁻ t, ∫⁻ z, chargePins d F (pack t z) ∂(volume.prod volume) ∂Measure.pi μ₀ := by
  have : ∀ i, SigmaFinite ((μ₀ i).prod (volume : Measure PhasePoint)) := fun i => by infer_instance
  unfold integrate law
  rw [density_pi (fun i => (μ₀ i).prod (volume : Measure PhasePoint)) d m fin,prod_withDensity_left (measurable_tensor m),
    lintegral_withDensity_eq_lintegral_mul (f:=fun z : Config I => ∏ i, d i (z.1 i)) _ ((measurable_tensor m).comp measurable_fst) f]
  exact split_pins μ₀ (charged m f)

end
end CoulombR12.Volume
