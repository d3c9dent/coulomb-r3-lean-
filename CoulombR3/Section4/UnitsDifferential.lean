import CoulombR3.Section4.UnitsAdmissible
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


set_option synthInstance.maxSize 8192

def first (b : ℝ) : (PhasePoint →L[ℝ] ℝ) →L[ℝ] PhasePoint →L[ℝ] ℝ :=
  b^3 • (ContinuousLinearMap.compL ℝ PhasePoint PhasePoint ℝ).flip (phase b⁻¹)

def dOne (P : ClassicalDensity T) (b t : ℝ) (z : PhasePoint) :=
  first b (P.phaseD (b^3*t) (phase b⁻¹ z))
def dTwo (P : ClassicalDensity T) (b t : ℝ) (z : PhasePoint) :=
  (first b).comp ((P.phaseDD (b^3*t) (phase b⁻¹ z)).comp (phase b⁻¹))

lemma scaled_joint (P : ClassicalDensity T) (h : Clock b T S) :
    ContinuousOn (uncurry (scaled b P.f)) (Icc 0 S ×ˢ univ) :=
  continuousOn_const.mul (P.fc.comp (timePhase b).continuous.continuousOn (timePhase_mem h))

lemma joint_one (P : ClassicalDensity T) (h : Clock b T S) :
    ContinuousOn (uncurry (dOne P b)) (Icc 0 S ×ˢ univ) :=
  (first b).continuous.comp_continuousOn
    (P.phaseC.comp (timePhase b).continuous.continuousOn (timePhase_mem h))

lemma joint_two (P : ClassicalDensity T) (h : Clock b T S) :
    ContinuousOn (uncurry (dTwo P b)) (Icc 0 S ×ˢ univ) :=
  continuousOn_const.clm_comp
    ((P.phaseC2.comp (timePhase b).continuous.continuousOn (timePhase_mem h)).clm_comp continuousOn_const)

lemma phase_one (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    HasFDerivAt (scaled b P.f t) (dOne P b t z) z :=
  ((P.phaseDeriv _ (h.mem ht) (phase b⁻¹ z)).comp z (phase b⁻¹).hasFDerivAt).fun_const_smul (b^3)

lemma phase_two (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    HasFDerivAt (dOne P b t) (dTwo P b t z) z :=
  (first b).hasFDerivAt.comp z ((P.phaseDeriv2 _ (h.mem ht)
    (phase b⁻¹ z)).comp z (phase b⁻¹).hasFDerivAt)

def cap (P : ClassicalDensity T) (b : ℝ) :=
  (|b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖)) * P.cf
lemma cap_pos (P : ClassicalDensity T) (bp : 0 < b) : 0 < cap P b := by
  have := P.hcf
  unfold cap
  positivity

lemma bounds (P : ClassicalDensity T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    scaled b P.f t z ≤ cap P b ∧ ‖dOne P b t z‖ ≤ cap P b ∧ ‖dTwo P b t z‖ ≤ cap P b := by
  have a := P.hcf
  have e : |b^3| ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [norm_nonneg (first b),mul_nonneg (norm_nonneg (first b)) (norm_nonneg (phase b⁻¹))]
  have q : ‖first b‖ ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [abs_nonneg (b^3),mul_nonneg (norm_nonneg (first b)) (norm_nonneg (phase b⁻¹))]
  have d : (‖first b‖ * ‖phase b⁻¹‖) ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [abs_nonneg (b^3),norm_nonneg (first b)]
  refine ⟨?_,((first b).le_opNorm _).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (P.bounded _ (h.mem ht) _) h.factor.le).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) a.le)
  · exact (mul_le_mul_of_nonneg_left (P.derivBound _ (h.mem ht) _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right q a.le)
  · unfold dTwo
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)).trans ?_
    rw [mul_comm ‖P.phaseDD _ _‖,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (P.derivBound2 _ (h.mem ht) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right d a.le)

end
end CoulombR3.Section4.Units
