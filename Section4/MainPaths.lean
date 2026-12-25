import CoulombR3.Section4.MainWasserstein
import CoulombR3.Section4.MainCharacteristics
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

/-- Pointwise Euclidean distance between two k-tuples, as a continuous
function of time. Its continuous-map norm is the uniform distance. -/
def pathDistance (u v : Fin k → Path T PhasePoint) : Path T ℝ :=
  ⟨fun t => Real.sqrt (∑ i, sq (u i t) (v i t)), by
    have a (i : Fin k) : Continuous (fun t => u i t) := (u i).continuous
    have b (i : Fin k) : Continuous (fun t => v i t) := (v i).continuous
    unfold Quadratic.sq
    fun_prop⟩

lemma pathDistance_meas :
    Measurable (uncurry (pathDistance (T:=T) (k:=k))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have a (i : Fin k) : Measurable (fun q : (Fin k → Path T PhasePoint) ×
      (Fin k → Path T PhasePoint) => q.1 i t) :=
    ContinuousMap.measurable_iff_eval.mp ((measurable_pi_apply i).comp measurable_fst) t
  have b (i : Fin k) : Measurable (fun q : (Fin k → Path T PhasePoint) ×
      (Fin k → Path T PhasePoint) => q.2 i t) :=
    ContinuousMap.measurable_iff_eval.mp ((measurable_pi_apply i).comp measurable_snd) t
  simp only [uncurry,pathDistance,ContinuousMap.coe_mk,Quadratic.sq]
  fun_prop

lemma pathDistance_le (u v : Fin k → Path T PhasePoint) :
    ‖pathDistance u v‖ ≤ Real.sqrt (2*k) * ‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖Real.sqrt (∑ i, sq (u i t) (v i t))‖ ≤ _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h (i : Fin k) : ‖u i t-v i t‖ ≤ ‖u-v‖ :=
    ((u i - v i).norm_coe_le_norm t).trans (norm_le_pi_norm (u-v) i)
  calc
    _ ≤ Real.sqrt (∑ _i : Fin k, 2 * ‖u-v‖^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply (sq_upper ..).trans
      gcongr
      exact h i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show (k:ℝ)*(2*‖u-v‖^2) = 2*k*‖u-v‖^2 by ring,Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)]

lemma trajectory_apply (kn : k ≤ n) (x : State n) (i : Fin k) (t : Seg T) :
    Marginal.paths T kn x i t = motion x t (Fin.castLE kn i) := by
  rw [forward x t.property.1]
  rfl

end
end CoulombR3.Section4.Main
