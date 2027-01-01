import CoulombR12.Returns.Pair

/-! Real-valued Fubini formula for finite-volume events on σ-finite spaces. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {E : Set (X × Y)}

def fibre (ν : Measure Y) (E : Set (X × Y)) (x : X) : ℝ :=
  ν.real (Prod.mk x ⁻¹' E)

theorem fibre_eq (ν : Measure Y) (h : MeasurableSet E) (x : X) :
    fibre ν E x = ∫ y, E.indicator (1 : X × Y → ℝ) (x,y) ∂ν := by
  rw [fibre,←integral_indicator_one (s:=Prod.mk x ⁻¹' E) (h.preimage (measurable_const.prodMk measurable_id))]
  exact integral_congr_ae (Eventually.of_forall fun y => indicator_comp_right (s:=E) (g:=(1:X × Y → ℝ)) (x:=y) (Prod.mk x))

theorem fibre_meas (ν : Measure Y) [SFinite ν] (h : MeasurableSet E) :
    Measurable (fibre ν E) := by
  rw [funext (fibre_eq ν h)]
  exact (StronglyMeasurable.integral_prod_right'
    (stronglyMeasurable_const.indicator h)).measurable

theorem fibre_fubini (h : MeasurableSet E) (b : (μ.prod ν) E ≠ ⊤ := by finiteness) :
    Integrable (fibre ν E) μ ∧ (μ.prod ν).real E = ∫ x, fibre ν E x ∂μ := by
  have hi : Integrable (E.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_indicator_iff h).mpr (integrableOn_const b)
  rw [funext (fibre_eq ν h),←integral_indicator_one h]
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

theorem fibre_reverse (h : MeasurableSet E) (b : (μ.prod ν) E ≠ ⊤ := by finiteness) :
    Integrable (fun y => μ.real ((fun x => (x,y)) ⁻¹' E)) ν ∧
    (μ.prod ν).real E = ∫ y, μ.real ((fun x => (x,y)) ⁻¹' E) ∂ν := by
  have hi : Integrable (E.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_indicator_iff h).mpr (integrableOn_const b)
  have e : (fun y => μ.real ((fun x => (x,y)) ⁻¹' E)) =
      fun y => ∫ x, E.indicator (1 : X × Y → ℝ) (x,y) ∂μ := by
    funext y
    rw [←integral_indicator_one (s:=(fun x => (x,y)) ⁻¹' E) (h.preimage (measurable_id.prodMk measurable_const))]
    exact integral_congr_ae (Eventually.of_forall fun x => indicator_comp_right (s:=E) (g:=(1:X × Y → ℝ)) (x:=x) (fun x => (x,y)))
  rw [e,←integral_indicator_one h]
  exact ⟨hi.integral_prod_right,integral_prod_symm _ hi⟩

theorem fibre_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : MeasurableSet E) {C : ℝ}
    (bound : ∀ᵐ x ∂μ, fibre ν E x ≤ C) : (μ.prod ν).real E ≤ μ.real univ * C := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=μ) (ν:=ν) h
  rw [e]
  exact (integral_mono_ae i (integrable_const C) bound).trans_eq (by rw [integral_const,smul_eq_mul])

end Returns
end
end CoulombR12
