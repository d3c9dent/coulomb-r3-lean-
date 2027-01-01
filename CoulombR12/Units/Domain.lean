import CoulombR12.Units.Weights

/-! The eleven real coordinates of (W). The two launch velocities are
rescaled in the same box as the two times and common launch position. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section4.MeanField (Evolution)
open CoulombR3.Section4.Units (Clock phase frame scaled cancel undo phase_inverse phase_apply
  density_law reverse_law)
namespace Units
open Returns
variable {T S b s t r R d η k : ℝ} {P : Density T} {Q : Density S}

/-- Both time orders and all three open spatial balls. -/
def domain (T R d : ℝ) : Set Test :=
  (lag d ∩ ((Icc 0 T ×ˢ ball 0 R) ×ˢ Icc 0 T)) ×ˢ (ball 0 R ×ˢ ball 0 R)

theorem domain_meas (T R d : ℝ) : MeasurableSet (domain T R d) :=
  ((lag_meas d).inter ((measurableSet_Icc.prod measurableSet_ball).prod measurableSet_Icc)).prod
    (measurableSet_ball.prod measurableSet_ball)

theorem tests_domain (T R d : ℝ) : tests T R d = volume.restrict (domain T R d) := by
  unfold tests away observations launches pairs times velocities
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.restrict_restrict (lag_meas d),
    Measure.prod_restrict,Measure.prod_restrict]
  rfl

def dilation (bp : 0 < b) : Test ≃ₗ[ℝ] Test :=
  let A : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfUnit (_root_.Units.mk0 (b^3) (by positivity))
  let B : R3 ≃ₗ[ℝ] R3 := LinearEquiv.smulOfUnit (_root_.Units.mk0 (b^2) (by positivity))
  let C : R3 ≃ₗ[ℝ] R3 := LinearEquiv.smulOfUnit (_root_.Units.mk0 b⁻¹ (by positivity))
  ((A.prodCongr B).prodCongr A).prodCongr (C.prodCongr C)

theorem dilation_apply (bp : 0 < b) (s t : ℝ) (x v w : R3) :
    dilation bp (((s,x),t),v,w) =
      (((b^3*s,b^2 • x),b^3*t),b⁻¹ • v,b⁻¹ • w) := rfl

theorem dilation_meas (bp : 0 < b) : Measurable (dilation bp) :=
  (dilation bp).toContinuousLinearEquiv.continuous.measurable

lemma box_ball (bp : 0 < b) {z : R3} (hz : z ∈ ball 0 R) :
    b^2 • z ∈ ball 0 (box b R) ∧ b⁻¹ • z ∈ ball 0 (box b R) := by
  rw [mem_ball_zero_iff] at hz
  have a : box b ‖z‖ < box b R := mul_lt_mul_of_pos_left hz (by positivity)
  exact ⟨mem_ball_zero_iff.mpr ((pos_box bp le_rfl).trans_lt a),
    mem_ball_zero_iff.mpr ((vel_box bp le_rfl).trans_lt a)⟩

theorem dilation_maps (h : Clock b T S) :
    MapsTo (dilation h.pos) (domain S R d) (domain T (box b R) (b^3*d)) := by
  rintro ⟨⟨⟨s,x⟩,t⟩,v,w⟩ ⟨⟨a,⟨hs,hx⟩,ht⟩,hv,hw⟩
  rw [dilation_apply]
  refine ⟨⟨?_,⟨h.mem hs,(box_ball h.pos hx).1⟩,h.mem ht⟩,
    (box_ball h.pos hv).2,(box_ball h.pos hw).2⟩
  change b^3*d ≤ |b^3*t - b^3*s|
  rw [← mul_sub,abs_mul,abs_of_pos h.factor]
  exact mul_le_mul_of_nonneg_left a h.factor.le

def factor (bp : 0 < b) := |LinearMap.det ((dilation bp).symm : Test →ₗ[ℝ] Test)|

/-- Only a fixed finite Jacobian is needed. -/
theorem volume_dilate (bp : 0 < b) :
    Measure.map (dilation bp) volume = ENNReal.ofReal (factor bp) • (volume : Measure Test) := by
  let : (volume : Measure Launch).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Observation).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Pair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Test).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  ext A hA
  rw [Measure.map_apply (dilation_meas bp) hA,Measure.addHaar_preimage_linearEquiv,
    smul_apply]
  rfl

theorem map_restricted_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} {A : Set X} {B : Set Y}
    (m : Measurable e) (hB : MeasurableSet B) (g : MapsTo e A B) (C : ℝ)
    (j : Measure.map e μ = ENNReal.ofReal C • ν) :
    Measure.map e (μ.restrict A) ≤ ENNReal.ofReal C • ν.restrict B := by
  rw [← Measure.restrict_smul,← j,Measure.restrict_map m hB]
  exact Measure.map_mono (Measure.restrict_mono g.subset_preimage le_rfl) m

theorem tests_dilate (h : Clock b T S) (R d : ℝ) :
    Measure.map (dilation h.pos) (tests S R d) ≤
      ENNReal.ofReal (factor h.pos) • tests T (box b R) (b^3*d) := by
  rw [tests_domain,tests_domain]
  exact map_restricted_le (dilation_meas h.pos) (domain_meas ..) (dilation_maps h) _ (volume_dilate _)

end Units
end
end CoulombR12
