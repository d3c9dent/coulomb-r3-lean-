import CoulombR12.PairKernel.Theorem
import CoulombR12.Returns.TwoTime

/-! ATG LagCross and DoubleVelocity with separation only inside one short cover interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortTwo
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' : ℝ} {L₀ : ℝ≥0∞} {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
    {x₀ v₀ : R3} {A : FlowData a T}

def Preserves (B : ExtendedBackground) (L : RoughSpatialField) :=
  ∀ t, MeasurePreserving (move B L t) volume volume

def Short (L : RoughSpatialField) (J : Set ℝ) :=
  ∀ t ∈ J, ∀ t' ∈ J, |t-t'| ≤ Local.localTime L.lip

lemma preserves (A : FlowData a T) : Preserves (Monitor.clock A) A.field := by
  intro t
  exact A.field.flow_measurePreserving (Kick.zero (Monitor.clock A)) (rootTime (Monitor.clock A) t).property
    (g:=fun _ => 0) integrableOn_zero (fun r _ => Local.canonical_sym A.toDensity r)

lemma double_hit (vol : Preserves B L)
    {s : ℝ} (hs : s ∈ Kick.span B) (ht : t ∈ Kick.span B) (gap : 0 < |t-s|)
    (short : |t-s| ≤ Local.localTime L.lip)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {E : Set PhasePoint} (mE : MeasurableSet E)
    (h : ∀ z ∈ E, ‖(move B L s z).1 - x₀‖ ≤ a)
    (g : ∀ z ∈ E, ‖(move B L t z).1 - v₀‖ ≤ b) :
    volume E ≤ ENNReal.ofReal (content a (3*b/|t-s|)) := by
  let T := move B L s
  let A := T '' E
  have mp := vol s
  have inj : Injective T := move_inj _ _ _
  have me : MeasurableSet A := (mp.measurable.measurableEmbedding inj).measurableSet_image.mpr mE
  have v : volume A = volume E := by
    rw [←mp.measure_preimage me.nullMeasurableSet]
    exact congrArg _ (preimage_image_eq E inj)
  rw [←v]
  refine sphere (x₀:=x₀) me ha (by positivity) ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩; exact h z hz
  let Y := (L.flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
  have core (z : PhasePoint) (hz : z ∈ A) : ‖(Y z t).1-v₀‖ ≤ b := by
    obtain ⟨w,hw,rfl⟩ := hz
    unfold Y T
    rw [move_at hs,L.flow_restart (Kick.zero B) hs ht,←move_at ht]
    exact g w hw
  intro x u w cu cw
  have low := Local.flow_expansion L (g:=fun _ => 0) integrableOn_zero hs ht short x u w
  have up := (norm_sub_le_norm_sub_add_norm_sub (Y (x,u) t).1 v₀ (Y (x,w) t).1).trans
    (add_le_add (core _ cu) ((norm_sub_rev _ _).le.trans (core (x,w) cw)))
  apply (le_div_iff₀ gap).mpr
  linarith only [show 14/15 * |t-s| * ‖u-w‖ ≤ b+b from low.trans up,hb]

lemma velocity_hit (vol : Preserves B L)
    {x₀ v₀ : R3} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ z ∈ E, ‖(move B L t z).1-x₀‖ ≤ a)
    (h₂ : ∀ z ∈ E, ‖(move B L t z).2-v₀‖ ≤ b) :
    volume E ≤ ENNReal.ofReal (content a b) := by
  let S := Metric.closedBall x₀ a ×ˢ Metric.closedBall v₀ b
  have m : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have sub : E ⊆ move B L t ⁻¹' S := fun z h =>
    ⟨by rw [Metric.mem_closedBall,dist_eq_norm];exact h₁ z h,
     by rw [Metric.mem_closedBall,dist_eq_norm];exact h₂ z h⟩
  refine (measure_mono sub).trans_eq ?_
  rw [(vol t).measure_preimage m.nullMeasurableSet]
  unfold S content
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_closedBall_R3 _ ha,
    volume_closedBall_R3 _ hb,← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_pos])]
  congr 1;ring

end
end CoulombR12.ShortTwo
