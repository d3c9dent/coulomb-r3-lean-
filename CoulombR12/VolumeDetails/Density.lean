import CoulombR12.PrefixVolume.Admission

/-! Time densities with a simultaneous pointwise upper bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VolumeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

/-- A measurable version below the given envelope at every point, even
if the envelope vanishes on a set that the weighted measure cannot see. -/
lemma version {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SigmaFinite ν]
    {f : ℝ → ℝ≥0∞} (me : Measurable f) (fin : ∀ t, f t ≠ ⊤)
    (le : μ ≤ ν.withDensity f) :
    ∃ p : ℝ → ℝ≥0∞, Measurable p ∧ μ = ν.withDensity p ∧ ∀ t, p t ≤ f t := by
  let ξ := ν.withDensity f
  let _ : SigmaFinite ξ := SigmaFinite.withDensity_of_ne_top' fin
  let g := fun t => min (μ.rnDeriv ξ t) 1
  have mg : Measurable g := (Measure.measurable_rnDeriv μ ξ).min measurable_const
  have eq : g =ᵐ[ξ] μ.rnDeriv ξ := by
    filter_upwards [Measure.rnDeriv_le_one_of_le (show μ ≤ ξ from le)] with t ht
    exact min_eq_left ht
  refine ⟨f*g,me.mul mg,?_,fun t => ?_⟩
  · rw [withDensity_mul ν me mg]
    exact ((withDensity_congr_ae eq).trans
      (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le le))).symm
  · exact (mul_le_mul_right (min_le_right _ _) (f t)).trans_eq (mul_one _)


end
end CoulombR12.VolumeDetails
