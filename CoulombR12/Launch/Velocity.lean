import CoulombR12.Launch.Independent
import CoulombR3.Section2.RoughPinVolume

/-! Velocity weight du/|u| against the same projected event. The
incoming velocity can be any fixed measurable function of launch time. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move


theorem velocity_outer (C : ℝ) (rp : 0 < r) {E : Set R3} (m : MeasurableSet E) :
    roughPinVelocityLaw C (E \ closedBall 0 r) ≤ ENNReal.ofReal r⁻¹ * volume E := by
  have j : MeasurableSet (E \ closedBall 0 r) := m.diff measurableSet_closedBall
  let F := (E \ closedBall (0:R3) r) ∩ closedBall 0 C
  have q : F ⊆ E := inter_subset_left.trans sdiff_subset
  rw [roughPinVelocityLaw,withDensity_apply _ j,Measure.restrict_restrict j]
  refine le_trans (b:=∫⁻ _u in F, ENNReal.ofReal r⁻¹)
    (setLIntegral_mono' (j.inter measurableSet_closedBall) ?_) ?_
  · intro u hu
    have t : r < ‖u‖ := lt_of_not_ge (fun b => hu.1.2 (mem_closedBall_zero_iff.mpr b))
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ rp t.le)
  · rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono q) _

theorem velocity_split (C : ℝ) (cp : 0 < C) (rp : 0 < r) {E : Set Launch}
    (m : MeasurableSet E) (s : E ⊆ Icc 0 T ×ˢ (univ : Set R3)) :
    (volume.prod (roughPinVelocityLaw C)) E ≤
      volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3 * r^2) +
      ENNReal.ofReal r⁻¹ * volume E := by
  let ν := roughPinVelocityLaw C
  let : IsFiniteMeasure ν := ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  let U := (univ : Set ℝ) ×ˢ closedBall (0:R3) r
  let V := Icc 0 T ×ˢ closedBall (0:R3) r
  have h : E ⊆ V ∪ (E \ U) := by
    intro e he
    by_cases a : e.2 ∈ closedBall 0 r
    · exact Or.inl ⟨(s he).1,a⟩
    exact Or.inr ⟨he,fun w => a w.2⟩
  change (volume.prod ν) E ≤ _
  refine (measure_mono h).trans ((measure_union_le ..).trans (add_le_add ?_ ?_))
  · unfold V; rw [Measure.prod_prod]
    exact mul_le_mul_right (roughPinVelocityLaw_ball C 0 rp) _
  · have j : MeasurableSet U := MeasurableSet.univ.prod measurableSet_closedBall
    rw [Measure.prod_apply (m.diff j),Measure.volume_eq_prod,Measure.prod_apply m,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    have e : Prod.mk t ⁻¹' (E \ U) = (Prod.mk t ⁻¹' E) \ closedBall (0:R3) r := by
      ext y; simp [U]
    dsimp only
    rw [e]
    exact velocity_outer _ rp (m.preimage (measurable_const.prodMk measurable_id))

def translate (f : ℝ → R3) (a : Launch) := (a.1,a.2 + f a.1)

lemma translate_volume {f : ℝ → R3} (m : Measurable f) :
    MeasurePreserving (translate f) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g:=fun s v => v + f s) (measurable_snd.add (m.comp measurable_fst))
    (Eventually.of_forall fun s => (measurePreserving_add_right volume (f s)).map_eq)

lemma reg_volume (P : Density T) (k : Range K L) (d p s : ℝ) (X Z : Curve) :
    volume (event P K d p s X Z) = ENNReal.ofReal (reg P K L d p s X Z) := by
  rw [reg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),law,launches,
    times,velocities,Measure.prod_restrict,Measure.restrict_apply (event_meas P k.closed d p s X Z),
    inter_eq_left.mpr (support P k d p s X Z)]
  rfl

theorem pin_cost (k : Range K L) (cp : 0 < C) (rp : 0 < r)
    (z : Z ∈ good P D p n) (h : test P K L d D n p X s ≤ A)
    {f : ℝ → R3} (m : Measurable f) {E : Set Launch}
    (admit : MapsTo (translate f) E (event P K d p s X Z)) :
    (volume.prod (roughPinVelocityLaw C)) E ≤
      volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3 * r^2) +
      ENNReal.ofReal r⁻¹ * ENNReal.ofReal A := by
  have y := event_meas P k.closed d p s X Z
  have j := translate_volume m
  refine (measure_mono (show E ⊆ translate f ⁻¹' event P K d p s X Z from admit)).trans
    ((velocity_split C cp rp (y.preimage j.measurable)
      (fun _ i => ⟨i.1,trivial⟩)).trans ?_)
  rw [j.measure_preimage y.nullMeasurableSet,reg_volume P k]
  exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal ((reg_le z).trans h)) _)

end LaunchTest
end
end CoulombR12
