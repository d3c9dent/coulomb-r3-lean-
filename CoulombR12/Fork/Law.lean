import CoulombR12.Fork.Meeting

/-! Price the two small translation velocities before applying a volume estimate to the retained region. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}

def law (T R : ℝ) := (times T).prod (roughPinVelocityLaw R)
def low (r : ℝ) := (univ : Set ℝ) ×ˢ closedBall (0:R3) r

lemma velocity_finite (h : 0 < R) : IsFiniteMeasure (roughPinVelocityLaw R) :=
  ⟨(roughPinVelocityLaw_total h).trans_lt ENNReal.ofReal_lt_top⟩

lemma law_finite (T : ℝ) (h : 0 < R) : IsFiniteMeasure (law T R) := by
  have := velocity_finite h
  unfold law
  infer_instance

lemma time_size (T : ℝ) : times T univ = ENNReal.ofReal T := by
  rw [times,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]

def mass (T R : ℝ) := T*(257 * unitBallVolumeR3 * R^2)

lemma low_cost (T : ℝ) (h : 0 < R) (rp : 0 < r) :
    law T R (low r) ≤ ENNReal.ofReal T * ENNReal.ofReal (257*unitBallVolumeR3*r^2) := by
  have := velocity_finite h
  rw [law,low,Measure.prod_prod,time_size]
  exact mul_le_mul_right (roughPinVelocityLaw_ball R 0 rp) _

lemma law_cost (tn : 0 ≤ T) (h : 0 < R) :
    law T R univ ≤ ENNReal.ofReal (mass T R) := by
  have := velocity_finite h
  rw [law,← univ_prod_univ,Measure.prod_prod,time_size,mass,ENNReal.ofReal_mul tn]
  exact mul_le_mul_right (roughPinVelocityLaw_total h) _

lemma velocity_restrict (R : ℝ) (rp : 0 < r) :
    (roughPinVelocityLaw R).restrict {v : R3 | r ≤ ‖v‖ ∧ ‖v‖ ≤ R} ≤
      ENNReal.ofReal r⁻¹ • volume := by
  let K := {v : R3 | r ≤ ‖v‖ ∧ ‖v‖ ≤ R}
  have m : MeasurableSet K := measurableSet_Icc.preimage measurable_id.norm
  apply Measure.le_iff.mpr
  intro E h
  let A := E ∩ K
  have a : MeasurableSet A := h.inter m
  rw [Measure.restrict_apply h,roughPinVelocityLaw,withDensity_apply _ a,
    Measure.restrict_restrict a,smul_apply,smul_eq_mul]
  refine le_trans (b:=∫⁻ _ in A ∩ closedBall (0:R3) R, ENNReal.ofReal r⁻¹)
    (setLIntegral_mono' (a.inter measurableSet_closedBall) (fun v hv =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ rp hv.1.2.1))) ?_
  rw [setLIntegral_const]
  exact mul_le_mul_right (measure_mono (inter_subset_left.trans inter_subset_left)) _

lemma law_restrict (T : ℝ) (h : 0 < R) (rp : 0 < r) :
    (law T R).restrict (valid T R r) ≤ ENNReal.ofReal r⁻¹ • volume := by
  have := velocity_finite h
  change (law T R).restrict (Icc 0 T ×ˢ {v : R3 | r ≤ ‖v‖ ∧ ‖v‖ ≤ R}) ≤ _
  rw [law,←Measure.prod_restrict,Measure.volume_eq_prod,←Measure.prod_smul_right]
  exact Measure.prod_mono (Measure.restrict_le_self.trans Measure.restrict_le_self)
    (velocity_restrict R rp)

end
end CoulombR12.Fork
