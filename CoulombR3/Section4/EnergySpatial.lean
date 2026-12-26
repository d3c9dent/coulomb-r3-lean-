import CoulombR3.Section4.EnergyParticle
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


def space (B : ExtendedBackground) (t : ℝ) := (law B t).map Prod.fst

variable (ht : t ∈ Icc 0 B.T)
include ht in
lemma prob : IsProbabilityMeasure (law B t) := B.hf_prob _ ht

include ht in
lemma space_prob : IsProbabilityMeasure (space B t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr (prob ht)

include ht in
lemma twin_prob : IsProbabilityMeasure (twin B t) := by
  have := prob ht
  unfold twin
  infer_instance

def densityCap (B : ExtendedBackground) := spatialMarginalBound B.toVlasovBackground
lemma cap_nn (B : ExtendedBackground) : 0 ≤ densityCap B := spatialMarginalBound_nonneg _

include ht in
lemma space_le : space B t ≤ ENNReal.ofReal (densityCap B) • volume := by
  apply Measure.le_iff.mpr
  intro E m
  rw [space,Measure.map_apply measurable_fst m,smul_apply,smul_eq_mul]
  have e : (Prod.fst : PhasePoint → R3) ⁻¹' E = E ×ˢ (univ : Set R3) := by ext;simp
  rw [e]
  exact phaseDensity_marginal_le _ ht m

include ht in
lemma sub_le (x : R3) :
    (space B t).map (fun y => x-y) ≤ ENNReal.ofReal (densityCap B) • volume := by
  let m : Measurable (fun y => x-y) := measurable_const.sub measurable_id
  apply Measure.le_iff.mpr
  intro E h
  rw [Measure.map_apply m h]
  apply (space_le ht _).trans
  rw [smul_apply,smul_apply,←Measure.map_apply m h,(Measure.measurePreserving_sub_left volume x).map_eq]

def localPower (p : ℝ) := (Metric.ball (0:R3) 1).indicator (fun x => ‖x‖^(-p))
def momentCap (B : ExtendedBackground) (p : ℝ) :=
  1 + densityCap B * ∫ x, localPower p x

lemma local_nn (p : ℝ) (x : R3) : 0 ≤ localPower p x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

lemma local_meas (p : ℝ) : Measurable (localPower p) :=
  (show Measurable (fun x : R3 => ‖x‖^(-p)) by fun_prop).indicator measurableSet_ball

lemma local_int (h : p < 3) : Integrable (localPower p) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine integrableOn_ball_of_norm_le_rpow (C:=1) (α:=p) (by simp [R3])
    (by simpa [R3] using h) (Eventually.of_forall fun x => ?_)
    (show Measurable (fun x : R3 => ‖x‖^(-p)) by fun_prop).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity),one_mul]

lemma cap_one (B : ExtendedBackground) (p : ℝ) : 1 ≤ momentCap B p :=
  le_add_of_nonneg_right (mul_nonneg (cap_nn B) (integral_nonneg (local_nn _)))

lemma power_split (hp : 0 < p) (x : R3) :
    ‖x‖^(-p) ≤ 1 + localPower p x := by
  by_cases h : ‖x‖ < 1
  · rw [localPower,indicator_of_mem (show x ∈ Metric.ball (0:R3) 1 by simpa [Metric.mem_ball] using h)]
    exact le_add_of_nonneg_left zero_le_one
  exact (Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp h) (neg_nonpos.mpr hp.le)).trans
    (le_add_of_nonneg_right (local_nn ..))

end
end CoulombR3.Section4.Energy
