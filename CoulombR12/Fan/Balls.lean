import CoulombR12.Fan.One
import CoulombR12.Initial.Rectangle

/-! Single- and double-date observation costs. The separation of the two dates must stay inside the local expansion interval. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

def cubic (B : IntervalBackground) := Initial.toll B * (B.C0 + B.Emax)^3
def sixth (B : IntervalBackground) := Initial.toll B * (15/14:ℝ)^3

lemma cubic_nn (B : IntervalBackground) : 0 ≤ cubic B :=
  mul_nonneg (Initial.toll_nonneg B) (pow_nonneg (by linarith [B.hC0,B.hEmax]) _)
lemma sixth_nn (B : IntervalBackground) : 0 ≤ sixth B :=
  mul_nonneg (Initial.toll_nonneg B) (by norm_num)

theorem ball_cost (ht : t ∈ Icc 0 B.T) (pp : 0 ≤ p) (x : R3)
    (a : ∀ z ∈ U, supported B z ∧ dist (free B z t).1 x ≤ p) :
    (Initial.law B).real U ≤ cubic B * p^3 := by
  let E := Initial.rectangle (x,0) p (B.C0+B.Emax)
  have m : MeasurableSet E := Initial.rectangle_meas ..
  have s : U ⊆ B.Φ t ⁻¹' E := by
    intro z hz
    refine ⟨(a z hz).2,mem_closedBall_zero_iff.mpr ?_⟩
    exact fan_characteristic_speed_bound B.toVlasovBackground z (a z hz).1 ht
  refine (measureReal_mono s).trans ?_
  rw [Initial.law,measureReal_def,←Measure.map_apply (B.hΦ_meas t) m,B.hΦ_transport t ht]
  have h := CharacteristicSample.phaseDensity_apply_le B.toVlasovBackground ht m
  have v : volume E ≠ ⊤ := Initial.rectangle_finite _ _ _
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v) h).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal B.hCf.le,←measureReal_def]
  simp only [E,Initial.rectangle,Measure.volume_eq_prod,measureReal_prod_prod,
    volume_real_closedBall_R3 _ pp,volume_real_closedBall_R3 _
      (show 0 ≤ B.C0+B.Emax by linarith [B.hC0,B.hEmax]),cubic,Initial.toll]
  ring

theorem two_cost (ht : t ∈ Icc 0 B.T) (hu : u ∈ Icc 0 B.T) (dp : 0 < d)
    (lag : d ≤ |u-t|) (sh : |u-t| ≤ Local.localTime B.L0) (pp : 0 ≤ p) (x y : R3)
    (a : ∀ z ∈ U, dist (free B z t).1 x ≤ p ∧ dist (free B z u).1 y ≤ p) :
    (Initial.law B).real U ≤ sixth B * (d^3)⁻¹ * p^6 := by
  let E := closedBall x p ×ˢ closedBall y p
  have e : MeasurableSet E := measurableSet_closedBall.prod measurableSet_closedBall
  let g := E.indicator (fun _ => (1:ℝ≥0∞))
  have m : Measurable g := measurable_const.indicator e
  have j : Icc 0 B.T ⊆ Icc (-B.Tbar) B.T := Icc_subset_Icc (by linarith [B.hTbar]) le_rfl
  have ne := (sub_ne_zero.mp (abs_pos.mp (dp.trans_le lag))).symm
  have c := B.two_time_lintegral_le (j ht) (j hu) ne sh m
  let f := fun z => ((B.Φ t z).1,(B.Φ u z).1)
  have mf : Measurable f := (B.hΦ_meas t).fst.prodMk (B.hΦ_meas u).fst
  have i : ∫⁻ z, g (f z) ∂Initial.law B = Initial.law B (f ⁻¹' E) := by
    rw [←lintegral_map m mf]; unfold g; rw [lintegral_indicator e,setLIntegral_one,Measure.map_apply mf e]
  have b : ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) =
      ENNReal.ofReal (unitBallVolumeR3*p^3)*ENNReal.ofReal (unitBallVolumeR3*p^3) := by
    rw [← lintegral_prod _ m.aemeasurable]; unfold g; rw [lintegral_indicator e,setLIntegral_one,Measure.prod_prod,
      IntervalBackground.volume_closedBall_R3 _ pp,IntervalBackground.volume_closedBall_R3 _ pp]
  simp_rw [B.hΨ_zero t ht,B.hΨ_zero u hu] at c
  rw [b,abs_sub_comm] at c
  have l := (measure_mono (μ:=Initial.law B) (show U ⊆ f ⁻¹' E from fun z hz => a z hz)).trans
    (i.symm.le.trans c)
  have v := ENNReal.toReal_mono (by finiteness) l
  have := B.hCf
  have := IntervalBackground.unitBallVolumeR3_pos
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at v
  refine v.trans ?_
  unfold sixth Initial.toll
  conv_rhs => rw [show B.Cf * unitBallVolumeR3 ^ 2 * (15/14:ℝ)^3 * (d^3)⁻¹ * p^6 =
    B.Cf * (15/14:ℝ)^3 * (d^3)⁻¹ * (unitBallVolumeR3*p^3*(unitBallVolumeR3*p^3)) by ring]
  gcongr

end
end CoulombR12.Fan
