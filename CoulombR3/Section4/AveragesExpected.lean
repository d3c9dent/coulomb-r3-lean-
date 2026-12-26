import CoulombR3.Section4.QuadraticContinuous
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}

variable [IsProbabilityMeasure ρ] [NeZero n] {E : Set PhasePoint}

/-- Initial empirical transport estimate. The hierarchy terminates at a mesh
of order N^(-1/6), so no passage of an infinite transport plan to a limit is needed. -/
theorem expectation (v : confined ρ R) (rp : 0 < R) :
    (∫ x, assign x ρ ∂copies ρ n) ≤ 1632 * R^2 * (n:ℝ)^(-(1/3:ℝ)) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m,w⟩ := split R np
  let a (j : ℕ) (x : State n) := scale R j * deviation R (j+1) ρ x
  have c (j : ℕ) (_ : j ∈ Finset.range m) :
      Integrable (a j) (copies ρ n) := (deviation_int _ _).const_mul _
  have d : (fun x => assign x ρ) ≤ᵐ[copies ρ n]
      (fun x => (∑ j ∈ Finset.range m, a j x) + scale R m) := by
    filter_upwards [sample_ae (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v) n] with x h
    exact dyadic rp h v m
  apply (integral_mono_ae ((assign_l2 v).integrable (by norm_num))
    ((integrable_finsetSum _ c).add (integrable_const _)) d).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_finsetSum _ c) (integrable_const _),integral_finsetSum _ c,
    integral_const,probReal_univ,one_smul]
  apply le_trans _ w
  apply add_le_add_left
  refine Finset.sum_le_sum fun i _ => ?_
  unfold a
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (expected_cell _ _) (by unfold scale; positivity)

end
end CoulombR3.Section4.Averages
