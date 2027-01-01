import CoulombR12.CycleMotion.Inverse

/-! Product measure change from pin records and one extra time to vertex-labelled dates and phases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMotion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleLocal
open Spread (stem stem_cut liftOut lift_mp lift_inj Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {S : Finset V}

variable (h : Layout D I) (F : FlowData a T) (H : V → Force T)

def pull (u v : V)
    (τ : V → ℝ) (P : V → PhasePoint) : Config I × ℝ :=
  let x := liftOut (h.reindex u v) τ
  (pack x.1 (readout h F H x.1 P), x.2)

lemma change (u v : V)
    (f : Config I × ℝ → ℝ≥0∞) (m : Measurable f) :
    (∫⁻ t, ∫⁻ z, ∫⁻ s, f (pack t z,s) ∂volume ∂(volume.prod volume)) =
      ∫⁻ τ, ∫⁻ P, f (pull h F H u v τ P) := by
  let g (t : (I → ℝ) × ℝ) (z : (I → PhasePoint) × PhasePoint) := f (pack t.1 z,t.2)
  have mg : Measurable (uncurry g) :=
    m.comp ((pack_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  let j (t : (I → ℝ) × ℝ) := ∫⁻ z, g t z ∂(volume.prod volume)
  have mj : Measurable j := mg.lintegral_prod_right'
  trans ∫⁻ x, j x ∂(volume.prod volume)
  · rw [lintegral_prod _ mj.aemeasurable]
    apply lintegral_congr
    intro t
    have k : Measurable (pack t) := pack_measurable.comp (measurable_const.prodMk measurable_id)
    exact lintegral_lintegral_swap (m.comp ((k.comp measurable_fst).prodMk measurable_snd)).aemeasurable
  rw [← (lift_mp (h.reindex u v)).lintegral_comp mj]
  apply lintegral_congr
  intro τ
  let y := liftOut (h.reindex u v) τ
  have k : Measurable (g y) := mg.comp (measurable_const.prodMk measurable_id)
  exact ((readout_mp h F H y.1).1.lintegral_comp k).symm

end
end CoulombR12.CycleMotion
