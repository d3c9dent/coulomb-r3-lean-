import CoulombR12.TwoSpread.Tree

/-! Low case of the integral identity, including the root phase. -/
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

variable (g₀ : Layout D I) (h₂ : Slots G (I ⊕ Fin 2))

lemma whole_step (data : ShortTwo.Preserves B L) (f : Measurable (uncurry F₀))
    (t : I → ℝ) :
    (∫⁻ z, chargePins ρ (wholeTest g₀ h₂ ρ α B L F₀) (TreeVolume.pack t z)
      ∂(volume.prod volume)) ≤ α * ∫⁻ z, h₂.pair F₀ z t := by
  by_cases b : inSpan B t
  · have a : Measurable (fun z => h₂.pair F₀ z t) :=
      (h₂.pair_m f).comp (measurable_id.prodMk measurable_const)
    have pk : Measurable (TreeVolume.pack t) :=
      pack_measurable.comp (measurable_const.prodMk measurable_id)
    let v := fun z => h₂.pair F₀ (g₀.initial B L (TreeVolume.pack t z)) t
    have mv : Measurable v := a.comp (g₀.initial_m.comp pk)
    refine le_trans (b := ∫⁻ z, α * v z ∂(volume.prod volume)) ?_ ?_
    · apply lintegral_mono
      intro z
      dsimp only [chargePins,wholeTest]
      rw [ite_eq_left (show inSpan B (clocks (TreeVolume.pack t z).1) from b)]
      exact excess_mul _ _
    rw [lintegral_const_mul _ mv,← (readout_mp g₀ data t).1.lintegral_comp mv]
    apply le_of_eq
    congr 1
    apply lintegral_congr
    intro z
    dsimp only [v]
    rw [restore g₀ data b]
  have c (z) : chargePins ρ (wholeTest g₀ h₂ ρ α B L F₀)
      (TreeVolume.pack t z) = 0 := by
    rw [chargePins,wholeTest,ite_eq_right (show ¬inSpan B (clocks (TreeVolume.pack t z).1) from b)]
    exact mul_zero _
  simp only [c,lintegral_zero]
  exact bot_le

theorem wholeCost (data : ShortTwo.Preserves B L)
    (u : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (f : Measurable (uncurry F₀)) (α : ℝ≥0∞) :
    integrate (pinLaw ρ) (wholeTest g₀ h₂ ρ α B L F₀) ≤
      α * ∫⁻ z, Model.timeMass G.edgeFinset (F₀ z) := by
  have k : Measurable fun t => ∫⁻ z, h₂.pair F₀ z t :=
    Measurable.lintegral_prod_right' ((h₂.pair_m f).comp (measurable_snd.prodMk measurable_fst))
  rw [TreeVolume.separate u fin (wholeTest_m g₀ h₂ u f),← whole_time h₂ f,← lintegral_const_mul _ k]
  exact lintegral_mono (whole_step g₀ h₂ data f)

end
end CoulombR12.TwoSpread
