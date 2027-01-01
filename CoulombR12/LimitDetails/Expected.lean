import CoulombR12.Convergence.Empirical

/-! An expected transport bound at each depth, before selecting the last dyadic level. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LimitDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Quadratic (assign confined assign_l2)
open CoulombR3.Section4.Averages (copies sample_ae expected_cell deviation_int cut)
open CoulombR3.Section4.Matching (dyadic scale deviation)
open scoped RealInnerProductSpace Interval
variable {n j : ℕ} {a T R C p : ℝ} {G : FlowData a T} {B : IntervalBackground}
    {ρ : Measure PhasePoint}
set_option linter.unusedSectionVars false

/-- Cost at the finest mesh, plus the expected discrepancies at each parent. -/
def budget (R : ℝ) (n j : ℕ) :=
  (∑ i ∈ Finset.range j, scale R i * (((2:ℝ)^(i+1))^3 / Real.sqrt n)) +
    scale R j

theorem expected [IsProbabilityMeasure ρ] [NeZero n] (v : confined ρ R)
    (rp : 0 < R) (m : ℕ) :
    (∫ x, assign x ρ ∂copies ρ n) ≤ budget R n m := by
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
  unfold budget
  apply add_le_add_left
  refine Finset.sum_le_sum fun i _ => ?_
  unfold a
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (expected_cell _ _) (by unfold scale; positivity)

end
end CoulombR12.LimitDetails
