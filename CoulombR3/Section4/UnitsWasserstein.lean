import CoulombR3.Section4.UnitsCosts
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


lemma sq_image (bp : 0 < b) (z w : PhasePoint) :
    Quadratic.sq (phase b z) (phase b w) ≤ stretch b^2 * Quadratic.sq z w := by
  unfold Quadratic.sq
  simp only [phase_apply,← smul_sub,norm_smul,Real.norm_of_nonneg bp.le,
    Real.norm_of_nonneg (show 0 ≤ (b^2)⁻¹ by positivity)]
  rw [mul_add,mul_pow,mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_left ..) 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le (le_max_right ..) 2) (sq_nonneg _))

lemma joint_image (bp : 0 < b) (x y : State n) :
    jointSq (array b n x) (array b n y) ≤ stretch b^2 * jointSq x y := by
  rw [jointSq,jointSq,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => sq_image bp _ _

lemma w_image (bp : 0 < b) (ρ σ : Measure PhasePoint) :
    w2 (ρ.map (phase b)) (σ.map (phase b)) ≤ stretch b * w2 ρ σ :=
  distance_push ρ σ sq_meas sq_nn (phase b).continuous.measurable
    (phase b⁻¹).continuous.measurable (cancel bp) (stretch_pos bp)
    (sq_image bp) (sq_image (inv_pos.mpr bp))

lemma jw_image (bp : 0 < b) (ρ σ : Measure (State k)) :
    jointW2 (ρ.map (array b k)) (σ.map (array b k)) ≤ stretch b * jointW2 ρ σ := by
  have m : Measurable (uncurry (jointSq (k:=k))) := by
    unfold uncurry jointSq Quadratic.sq
    fun_prop
  exact distance_push ρ σ m jointSq_nn (array b k).continuous.measurable
    (array b⁻¹ k).continuous.measurable (array_cancel bp) (stretch_pos bp)
    (joint_image bp) (joint_image (inv_pos.mpr bp))

lemma empirical_law (bp : 0 < b) (x : State n) (ht : 0 ≤ t) :
    MeasurePreserving (phase b) (empirical (run x (b^3*t)))
      (empirical (run (array b n x) t)) := by
  have m := (phase b).continuous.measurable
  refine ⟨m,?_⟩
  rw [runs bp x ht,empirical,empirical,Measure.map_map m (measurable_of_finite _)]
  rfl

lemma observed_up (v : F.Valid P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    (frame F h).observed (array b n x) t ≤ stretch b * F.observed x (b^3*t) := by
  unfold Evolution.observed
  rw [← (empirical_law h.pos x ht.1).map_eq,← (frame_law v h ht).map_eq]
  exact w_image h.pos _ _

lemma observed_down (v : F.Valid P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    F.observed x (b^3*t) ≤ stretch b⁻¹ * (frame F h).observed (array b n x) t := by
  unfold Evolution.observed
  rw [← (reverse_law h.pos (empirical_law h.pos x ht.1)).map_eq,
    ← (reverse_law h.pos (frame_law v h ht)).map_eq]
  exact w_image (inv_pos.mpr h.pos) _ _

end
end CoulombR3.Section4.Units
