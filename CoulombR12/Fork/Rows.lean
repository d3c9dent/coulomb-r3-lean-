import CoulombR12.Fork.Track

/-! Fubini bounds for arbitrary measurable subevents. No projection needs to be assumed Borel. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {π : Measure γ} {c : ℝ≥0∞}
  {S : Set (α × β)} {I : Set α} {J : Set β}

theorem rows [SFinite ν] (h : MeasurableSet S) (m : MeasurableSet I)
    (u : ∀ x ∈ S, x.1 ∈ I) (g : ∀ x ∈ I, ν (Prod.mk x ⁻¹' S) ≤ c) :
    (μ.prod ν) S ≤ c * μ I := by
  rw [Measure.prod_apply h,← setLIntegral_const,← lintegral_indicator m]
  apply lintegral_mono
  intro x
  by_cases e : x ∈ I
  · rw [indicator_of_mem e]; exact g x e
  rw [indicator_of_notMem e]
  exact (measure_mono (t:=∅) (fun _ z => e (u (_,_) z))).trans measure_empty.le

theorem cols [SFinite μ] [SFinite ν] (h : MeasurableSet S) (m : MeasurableSet J)
    (u : ∀ x ∈ S, x.2 ∈ J) (g : ∀ x ∈ J, μ ((fun y => (y,x)) ⁻¹' S) ≤ c) :
    (μ.prod ν) S ≤ c * ν J := by
  rw [Measure.prod_apply_symm h,← setLIntegral_const,← lintegral_indicator m]
  apply lintegral_mono
  intro x
  by_cases e : x ∈ J
  · rw [indicator_of_mem e]; exact g x e
  rw [indicator_of_notMem e]
  exact (measure_mono (t:=∅) (fun _ z => e (u (_,_) z))).trans measure_empty.le

theorem swap_inside [SFinite μ] [SFinite ν] [SFinite π] :
    MeasurePreserving (fun z : (α × β) × γ => ((z.1.1,z.2),z.1.2)) ((μ.prod ν).prod π)
      ((μ.prod π).prod ν) :=
  (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ π ν)).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ ν π))

theorem shift_inside [SFinite μ] [SFinite ν] [SFinite π] :
    MeasurePreserving (fun z : (α × β) × γ => (z.1.2,(z.1.1,z.2))) ((μ.prod ν).prod π)
      (ν.prod (μ.prod π)) :=
  Measure.measurePreserving_swap.comp swap_inside

end
end CoulombR12.Fork
