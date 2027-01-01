import CoulombR12.Shooting.Rank

/-! Haar measure estimates on affine slices, including shrinking domains. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Slices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r p K c d : ℝ} {x y : E} {A : U →L[ℝ] E} {H D : Set E}
open Shooting

variable [MeasureSpace U] [BorelSpace U] [Measure.IsAddHaarMeasure (volume : Measure U)]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Translate each affine slice into the target, then integrate in the transverse variable. -/
lemma slice_bound (A : U →L[ℝ] E) (hm : MeasurableSet H)
    (sub : H ⊆ closedBall x r)
    (diam : ∀ (y : E) (v w : U), y+A v ∈ H → y+A w ∈ H → ‖v-w‖ ≤ p) :
    volume (closedBall (0:U) r) * volume H ≤
    volume (closedBall (0:U) p) * volume (closedBall x ((1+‖A‖)*r)) := by
  let g : U × E → U × E := fun z => (z.1,z.2+A z.1)
  have mp : MeasurePreserving g volume volume :=
    (MeasurePreserving.id (volume : Measure U)).skew_product (g:=fun u y => y + A u)
      (measurable_snd.add (A.continuous.measurable.comp measurable_fst))
      (Eventually.of_forall fun u => (measurePreserving_add_right volume (A u)).map_eq)
  let B := closedBall (0:U) r
  let M := g ⁻¹' (B ×ˢ H)
  have hB : MeasurableSet B := measurableSet_closedBall
  let D := closedBall x ((1+‖A‖)*r)
  have hD : MeasurableSet D := measurableSet_closedBall
  rw [← Measure.prod_prod,← Measure.volume_eq_prod,
    ← mp.measure_preimage (hB.prod hm).nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_apply_symm (mp.measurable (hB.prod hm)),
    ← setLIntegral_const, ← lintegral_indicator hD]
  apply lintegral_mono
  intro y
  let W := (fun u => (u,y)) ⁻¹' M
  by_cases h : W.Nonempty
  · obtain ⟨w,hw⟩ := h
    change w ∈ B ∧ y + A w ∈ H at hw
    have hw' : ‖w‖ ≤ r := by simpa [B] using hw.1
    have hy : y ∈ D := by
      change dist y x ≤ _
      calc
        _ ≤ dist y (y + A w) + dist (y + A w) x := dist_triangle _ _ _
        _ ≤ ‖A‖*r + r := by
          rw [dist_self_add_right]
          exact add_le_add (A.le_of_opNorm_le_of_le le_rfl hw') (sub hw.2)
        _ = _ := by ring
    rw [indicator_of_mem hy,← Measure.addHaar_closedBall_center volume w]
    apply measure_mono
    intro v hv
    rw [mem_closedBall,dist_eq_norm]
    exact diam y v w hv.2 hw.2
  change volume W ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
  exact bot_le

/-- A rank-m slice in a radius-r ball. The powers of r are left uncancelled
so this also applies to product spaces with arbitrary coordinate order. -/
lemma slice (A : U →L[ℝ] E) (hm : MeasurableSet H) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (sub : H ⊆ closedBall x r)
    (diam : ∀ (y : E) (v w : U), y+A v ∈ H → y+A w ∈ H → ‖v-w‖ ≤ p) :
    r ^ Module.finrank ℝ U * volume.real H ≤
    p ^ Module.finrank ℝ U * volume.real (closedBall x ((1+‖A‖)*r)) := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
    (slice_bound A hm sub diam)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at h
  change volume.real (closedBall (0:U) r) * volume.real H ≤
    volume.real (closedBall (0:U) p) * volume.real (closedBall x ((1+‖A‖)*r)) at h
  rw [Measure.addHaar_real_closedBall volume _ hr,Measure.addHaar_real_closedBall volume _ hp,
    mul_comm _ (volume.real (ball (0:U) 1)),mul_assoc,
    mul_comm (p^_) (volume.real (ball (0:U) 1)),mul_assoc] at h
  exact le_of_mul_le_mul_left h (ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

end
end CoulombR12.Slices
