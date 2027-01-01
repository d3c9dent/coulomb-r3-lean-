import CoulombR12.CycleExchange.One

/-! Transfer an integral using a uniform bound for sections in a skipped coordinate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleExchange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [MeasurableSpace Y] {i : I} {μ ν : I → Measure X} [∀ j, SigmaFinite (μ j)]
    [∀ j, SigmaFinite (ν j)] {ρ : Measure Y}
    {f g : Y × (I → X) → ℝ≥0∞} {K : ℝ≥0∞}

theorem disintegrate (i : I) (μ : I → Measure X) [∀ j, SigmaFinite (μ j)]
    (φ : (I → X) → ℝ≥0∞) (m : Measurable φ) :
    (∫⁻ x, φ x ∂Measure.pi μ) =
      ∫⁻ y, ∫⁻ q, φ (back i y q) ∂μ i ∂Measure.pi (fun j : others i => μ j) := by
  rw [← (preserves μ i).lintegral_comp m]
  exact lintegral_prod (fun x => φ (uncurry (back i) x)) (m.comp (back_m i)).aemeasurable

theorem compare [Nonempty X] (mf : Measurable f) (mg : Measurable g)
    (same : ∀ j, j ≠ i → μ j = ν j)
    (bound : ∀ y x, (∫⁻ q, f (y,update x i q) ∂μ i) ≤
      ∫⁻ q, g (y,update x i q) ∂ν i) :
    (∫⁻ t, f t ∂ρ.prod (Measure.pi μ)) ≤ ∫⁻ t, g t ∂ρ.prod (Measure.pi ν) := by
  rw [lintegral_prod _ mf.aemeasurable,lintegral_prod _ mg.aemeasurable]
  apply lintegral_mono
  intro y
  have e : (fun j : others i => μ j) = fun j : others i => ν j :=
    funext (fun j => same j (Finset.mem_erase.mp j.property).1)
  dsimp only
  rw [disintegrate i μ (fun x => f (y,x)) (mf.comp (measurable_const.prodMk measurable_id)),
    disintegrate i ν (fun x => g (y,x)) (mg.comp (measurable_const.prodMk measurable_id)),e]
  apply lintegral_mono
  intro x
  simpa only [back_update] using bound y (back i x (Classical.arbitrary X))

def skips (i : I) (f : Y × (I → X) → ℝ≥0∞) :=
  ∀ y x q, f (y,update x i q) = f (y,x)

theorem restrict [Nonempty X] {s : Set (Y × (I → X))}
    (ms : MeasurableSet s) (mf : Measurable f) (skip : skips i f)
    (same : ∀ j, j ≠ i → μ j = ν j)
    (bound : ∀ y x, μ i {q | (y,update x i q) ∈ s} ≤ K * ν i univ) :
    (∫⁻ t in s, f t ∂ρ.prod (Measure.pi μ)) ≤ K * ∫⁻ t, f t ∂ρ.prod (Measure.pi ν) := by
  rw [←lintegral_indicator ms,←lintegral_const_mul _ mf]
  refine compare (mf.indicator ms) (measurable_const.mul mf) same ?_
  intro y x
  let E := {q | (y,update x i q) ∈ s}
  have me : MeasurableSet E :=
    (measurable_const.prodMk (measurable_update x)) ms
  have eq : (fun q => s.indicator f (y,update x i q)) = E.indicator fun _ => f (y,x) := by
    funext q
    by_cases h : (y,update x i q) ∈ s
    · rw [indicator_of_mem h,indicator_of_mem (show q ∈ E from h),skip]
    rw [indicator_of_notMem h,indicator_of_notMem (show q ∉ E from h)]
  rw [eq,lintegral_indicator me,setLIntegral_const]
  simp_rw [skip y x]
  rw [lintegral_const,mul_comm K (f (y,x)),mul_assoc]
  exact mul_le_mul_right (bound y x) _

end
end CoulombR12.CycleExchange
