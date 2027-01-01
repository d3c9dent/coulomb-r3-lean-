import CoulombR12.CycleCentre.Fold

/-! Remove the null surplus of the projected set before estimating each fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCentre
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open Interior (size size_center)
open Projection (Hull)
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {R S : Set (PhasePoint × (PhasePoint × Y))} {u : Set (PhasePoint × Y)}
    {f : PhasePoint × Y → ℝ≥0∞} {g : PhasePoint × (PhasePoint × Y) → ℝ≥0∞}
    {D C r : ℝ≥0∞} {t : ℝ} {p z : PhasePoint} {y : Y}

def Allows (ν : Measure Y) (S : Set (PhasePoint × PhasePoint × Y))
    (f : PhasePoint × Y → ℝ≥0∞) (D : ℝ≥0∞) :=
  ∀ u : Set (PhasePoint × Y), MeasurableSet u →
    (∀ x ∈ u, ∃ z, (x.1,z,x.2) ∈ S) → (∫⁻ x in u, f x ∂(volume.prod ν)) ≤ D

lemma cost (h : Hull (volume.prod (volume.prod ν)) S R) (mf : Measurable f)
    (a : ∀ p y, volume {z | (p,z,y) ∈ S} ≤ C) (bound : Allows ν S f D) :
    (∫⁻ x, weigh R f x ∂(volume.prod (volume.prod ν))) ≤ C * D := by
  let μ : Measure (PhasePoint × PhasePoint × Y) := volume.prod (volume.prod ν)
  let bad := {x | ¬(x ∈ R → x ∈ S)}
  have z : μ (toMeasurable μ bad) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h.real
  let U := R \ toMeasurable μ bad
  have m : MeasurableSet U := h.meas.diff (measurableSet_toMeasurable ..)
  have s : U ⊆ S := fun x b => by_contra fun e =>
    b.2 (subset_toMeasurable μ bad (fun f => e (f b.1)))
  have g : ∀ᵐ x ∂(volume.prod (volume.prod ν)), weigh R f x = weigh U f x := by
    have r : ∀ᵐ x ∂(volume.prod (volume.prod ν)), x ∈ R → x ∈ U := by
      filter_upwards [ae_iff.mpr (show μ {x | ¬x ∉ toMeasurable μ bad} = 0 by simpa using z)] with x b
      exact fun l => ⟨l,b⟩
    filter_upwards [r] with x y
    by_cases b : x ∈ R
    · simp [weigh,b,y b]
    simp [weigh,b,show x ∉ U from fun e => b (s.trans h.sub e)]
  rw [lintegral_congr_ae g,fold ν m mf]
  let B := {x | area U x ≠ 0}
  have mb : MeasurableSet B := (area_m m (measurableSet_singleton 0)).compl
  have q := bound B mb (by
    intro x p
    obtain ⟨z,v⟩ := nonempty_of_measure_ne_zero (show volume {z | (x.1,z,x.2) ∈ U} ≠ 0 from p)
    exact ⟨z,s v⟩)
  rw [← lintegral_indicator mb] at q
  refine le_trans ?_ (mul_le_mul' le_rfl q)
  rw [←lintegral_const_mul _ (mf.indicator mb)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases b : x ∈ B
  · rw [indicator_of_mem b]
    refine mul_le_mul' ?_ le_rfl
    exact le_trans (measure_mono (fun {_} u => s u)) (a x.1 x.2)
  rw [show area U x = 0 from not_ne_iff.mp b,zero_mul]
  exact bot_le

end
end CoulombR12.CycleCentre
