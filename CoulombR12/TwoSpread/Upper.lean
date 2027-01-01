import CoulombR12.TwoSpread.Scan

/-! High case with the initialization and the fixed edge held fixed through the free phase change. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoSpread
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Lag Spread
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V}
    {B : ExtendedBackground} {L : RoughSpatialField}
    {o : V} {t : I → ℝ} {K α β γ : ℝ≥0∞}

open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality PinMoment
open TwoChords TwoChords.Paper TwoChords.CoreGraph Anchor
variable {ρ : I → RoughPin → ℝ≥0∞} {u₀ : I → ℝ} {p₀ : I → RoughPin}
    {F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞} {X₀ : ℝ → Anchor.Pair}

variable (g : Frame D I) (h₃ : Slots G (Others g.slot ⊕ Fin 2))
    {ρ₁ : Others g.slot → RoughPin → ℝ≥0∞}

theorem leftCost (data : ShortTwo.Preserves B L) (m : Continuous X₀)
    (j : RoughPin) (u : ∀ i, Measurable (ρ₁ i)) (fin : ∀ i y, ρ₁ i y ≠ ⊤)
    (f : Measurable (uncurry F₀)) (α : ℝ≥0∞) :
    (∫⁻ p, leftTest g h₃ ρ₁ α B L X₀ j F₀ p ∂Measure.pi (pinLaw ρ₁)) ≤
    α * Model.mass (sites g) (fun z => Model.timeMass G.edgeFinset (F₀ z)) 0 := by
  have v : Measurable (fun p => g.plant B L X₀ (merge g.slot j p)) :=
    Measurable.of_eval fun i => g.plant_m _ _ (fun _ t => m.measurable.comp t)
      (merge_m measurable_const measurable_id) i
  have a : Measurable (leftTest g h₃ ρ₁ α B L X₀ j F₀) :=
    excess_m (measurable_tensor u)
      (measurable_const.mul ((h₃.pair_m f).comp (v.prodMk clocks_m)))
  rw [split_left u fin a,← h₃.change_order f,← lintegral_const_mul _ (high_time h₃ f _)]
  apply lintegral_mono
  intro t
  have k : Measurable (fun z => h₃.pair F₀ z t) :=
    (h₃.pair_m f).comp (measurable_id.prodMk measurable_const)
  have q : Measurable (stitch t) := by unfold stitch;fun_prop
  dsimp only
  rw [← fixed_phases g data m j t k]
  refine (lintegral_mono (fun z => excess_mul (deposit ρ₁ (stitch t z))
    (α * h₃.pair F₀ (g.plant B L X₀ (merge g.slot j (stitch t z))) t))).trans_eq ?_
  exact lintegral_const_mul _ (k.comp (v.comp q))

end
end CoulombR12.TwoSpread
