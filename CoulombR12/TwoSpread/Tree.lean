import CoulombR12.ShortLag.Patch
import CoulombR3.Section3.ConfirmAtTree

/-! The free tree at fixed dates. Phase volume preservation replaces the earlier whole-interval roughness bound. -/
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

lemma exchange_mp (tree : D.IsTree) (o : V) (data : ShortTwo.Preserves B L)
    (τ : V → ℝ) (s₀ : ℝ) :
    MeasurePreserving (exchange tree o B L τ s₀) volume volume ∧
      Injective (exchange tree o B L τ s₀) := by
  let s := Finset.univ.erase o
  let f (P : V → PhasePoint) := move B L s₀ (P o)
  let h (P : V → PhasePoint) := update P o (f P)
  have g : MeasurePreserving h volume volume := by
    refine update_mp (μ:=fun _ => volume) (i:=o) (F:=f)
      ((data s₀).measurable.comp (measurable_pi_apply o)) ?_
    intro P
    simpa [f] using data s₀
  have i : Injective h := by
    intro x y e
    funext u
    have p := congrFun e u
    by_cases w : u = o
    · subst u
      apply move_inj B L s₀
      simpa [h,f] using p
    simpa [h,w] using p
  have l : o ∉ s := Finset.notMem_erase _ _
  obtain ⟨m,j⟩ := ShortLag.diff_mp data (stem_cut tree o o s l) τ
  have a : exchange tree o B L τ s₀ =
      h ∘ patch (diff B L (stem tree o o) τ) s := by
    funext P y
    by_cases n : y = o
    · subst y; simp [h,f,patch,l,exchange]
    simp [h,f,patch,s,n,exchange]
  rw [a]
  exact ⟨g.comp m,i.comp j⟩

lemma phases_mp (tree : D.IsTree) (a : I ≃ {y : V // y ≠ o})
    (data : ShortTwo.Preserves B L) (τ : V → ℝ) (s₀ : ℝ) :
    MeasurePreserving (phases tree a B L τ s₀) volume (volume.prod volume) ∧
      Injective (phases tree a B L τ s₀) :=
  ⟨(lift_mp a).comp (exchange_mp tree o data τ s₀).1,
    (lift_inj a).comp (exchange_mp tree o data τ s₀).2⟩

variable (h : Layout D I)

lemma readout_mp (data : ShortTwo.Preserves B L) (t : I → ℝ) :
    MeasurePreserving (h.readout B L t) volume (volume.prod volume) ∧
      Injective (h.readout B L t) :=
  phases_mp h.tree h.index data _ _

lemma restore (data : ShortTwo.Preserves B L) (m : ∀ i, t i ∈ Kick.span B)
    (P : V → PhasePoint) :
    h.initial B L (pack t (h.readout B L t P)) = P := by
  apply (readout_mp h data t).2
  generalize h.readout B L t P = y
  apply Prod.ext
  · exact funext fun i => h.at_pin i (m i) _
  change update _ h.root _ h.root = _
  rw [update_self]
  exact h.at_root t _

end
end CoulombR12.TwoSpread
