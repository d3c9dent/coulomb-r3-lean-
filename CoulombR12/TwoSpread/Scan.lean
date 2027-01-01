import CoulombR12.TwoSpread.Lower
import CoulombR3.Section3.ConfirmAtPair

/-! At fixed times the free phases in the two trees preserve product volume. -/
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

variable (g : Frame D I)
section
variable (B : ExtendedBackground) (X₀ : ℝ → Anchor.Pair)
    (u₀ : Others g.slot → ℝ)

theorem scan_mp (d : ShortTwo.Preserves B L) :
    MeasurePreserving (scan g B L X₀ u₀) volume volume := by
  have m : Measurable (Paper.row g B L X₀ u₀) := by
    apply Measurable.of_eval
    intro i
    have v : Measurable (fun p => insertAll g p (g.pred i.val)) :=
      (measurable_pi_apply _).comp measurable_updateFinset
    refine (g.direct_m _).comp (((d _).measurable.comp (measurable_pi_apply i)).sub ?_)
    unfold Frame.view
    split_ifs
    · exact measurable_const
    · exact measurable_const
    exact (d _).measurable.comp v
  have a : MeasurePreserving (Lag.patch (Paper.row g B L X₀ u₀) Finset.univ)
      volume volume := by
    apply rows (fun v => D.dist g.left v.val) _ m
    · intro i p q e
      have eq : insertAll g p (g.pred i.val) = insertAll g q (g.pred i.val) := by
        simp only [insertAll,updateFinset_def]
        split
        next m =>
          exact e _ (Or.inr (Nat.lt_of_succ_le (g.below _
            ((site_iff g _).mp i.property).1).le))
        rfl
      simp only [Paper.row,e _ (Or.inl rfl),eq]
    · intro i p
      simp only [Paper.row,update_self,inserted]
      exact (direct_mp g _).comp ((shift_mp _).comp (d _))
  rw [show Lag.patch (Paper.row g B L X₀ u₀) Finset.univ = Paper.row g B L X₀ u₀ from by
    funext p i; simp [Lag.patch] ] at a
  exact (reindex_mp g).comp a

end

theorem fixed_phases (data : ShortTwo.Preserves B L)
    (m : Continuous X₀) (j : RoughPin) (u₀ : Others g.slot → ℝ)
    {F : (V → PhasePoint) → ℝ≥0∞} (f : Measurable F) :
    (∫⁻ p, F (g.plant B L X₀ (merge g.slot j (stitch u₀ p)))) =
      Model.mass (sites g) F 0 := by
  have e : Measurable fun p => F (g.plant B L X₀ (merge g.slot j (stitch u₀ p))) := by
    apply f.comp
    apply Measurable.of_eval
    intro i
    exact g.plant_m _ _ (fun _ v => m.measurable.comp v)
      (merge_m measurable_const (by unfold stitch;fun_prop)) _
  rw [← (scan_mp g B X₀ u₀ data).lintegral_comp e]
  apply lintegral_congr
  intro p
  rw [reconstruct]
  rfl

end
end CoulombR12.TwoSpread
