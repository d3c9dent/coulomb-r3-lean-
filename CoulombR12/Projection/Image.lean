import CoulombR12.Projection.Branch

/-! Projection through unobserved histories with equality in the completed measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology
namespace CoulombR12.Projection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open PiNat TopologicalSpace PolishSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {f : (ℕ → ℕ) → Y}

/-- Every point of the image is covered. Almost every point of the cover is
witnessed. No measurability of a choice of witness is needed. -/
structure Hull (μ : Measure Y) (s t : Set Y) : Prop where
  meas : MeasurableSet t
  sub : s ⊆ t
  real : ∀ᵐ y ∂μ, y ∈ t → y ∈ s

theorem analytic [TopologicalSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    (μ : Measure Y) [SFinite μ] {s : Set Y} (h : AnalyticSet s) :
    ∃ t, Hull μ s t := by
  rw [AnalyticSet] at h
  obtain ⟨ν,hν,d,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  rcases h with rfl|⟨g,hg,rfl⟩
  · exact ⟨_,MeasurableSet.empty,Subset.rfl,Eventually.of_forall fun _ h => h⟩
  exact ⟨_,measurableSet_toMeasurable ν _,subset_toMeasurable ν _,
    (witness (μ:=ν) hg).filter_mono d.ae_le⟩

theorem project [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure Y) [SFinite μ] {s : Set X} {g : X → Y}
    (m : MeasurableSet s) (mg : Measurable g) :
    ∃ t, Hull μ (g '' s) t := by
  let := upgradeStandardBorel Y
  exact analytic μ (m.analyticSet_image mg)

/-- Remove the null surplus before taking a pointwise section estimate. -/
lemma Hull.core {s t : Set Y} (h : Hull μ s t) :
    ∃ u, MeasurableSet u ∧ u ⊆ s ∧ μ t = μ u := by
  let bad := {y | ¬ (y ∈ t → y ∈ s)}
  have z : μ (toMeasurable μ bad) = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h.real
  refine ⟨_,h.meas.diff (measurableSet_toMeasurable μ bad),?_,(measure_sdiff_null z).symm⟩
  exact fun y p => by_contra fun e => p.2 (subset_toMeasurable μ bad (fun f => e (f p.1)))

end
end CoulombR12.Projection
