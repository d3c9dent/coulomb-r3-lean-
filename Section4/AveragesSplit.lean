import CoulombR3.Section4.AveragesDeviation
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

lemma cut (h : 1 ≤ s) : ∃ j : ℕ, s ≤ 2^j ∧ (2:ℝ)^j ≤ 2*s := by
  have p : ∃ j : ℕ, s < 2^j := pow_unbounded_of_one_lt s (by norm_num)
  have d : Nat.find p ≠ 0 := fun e => by
    have a := Nat.find_spec p
    rw [e,pow_zero] at a
    linarith
  refine ⟨_,(Nat.find_spec p).le,?_⟩
  have e := not_lt.mp (Nat.find_min p (show Nat.find p-1 < Nat.find p by omega))
  conv_lhs => rw [show Nat.find p = (Nat.find p-1)+1 by omega,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left e (by norm_num)

lemma split (R : ℝ) (np : 1 ≤ (n:ℝ)) :
    ∃ j : ℕ, (∑ i ∈ Finset.range j, scale R i * (((2:ℝ)^(i+1))^3 / Real.sqrt n)) +
      scale R j ≤ 1632 * R^2 * (n:ℝ)^(-(1/3:ℝ)) := by
  have p : 0 < (n:ℝ) := zero_lt_one.trans_le np
  obtain ⟨j,a,b⟩ := cut (Real.one_le_rpow np (by norm_num : (0:ℝ) ≤ 1/6))
  refine ⟨j,?_⟩
  have v (i : ℕ) : scale R i * (((2:ℝ)^(i+1))^3 / Real.sqrt n) =
      768 * R^2 / Real.sqrt n * (2:ℝ)^i := by
    unfold scale
    rw [pow_succ]
    field_simp
    ring
  simp_rw [v]
  have c : (∑ i ∈ Finset.range j, (2:ℝ)^i) ≤ 2*(n:ℝ)^(1/6:ℝ) := by
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    linarith
  rw [←Finset.mul_sum]
  have w := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 768*R^2/Real.sqrt n)
  have e : scale R j ≤ 96 * R^2 / ((n:ℝ)^(1/6:ℝ))^2 := by
    unfold scale
    rw [div_pow,←mul_div_assoc]
    rw [show 6*(4*R)^2=96*R^2 by ring]
    gcongr
  apply (add_le_add w e).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast p.le, show (1/6:ℝ)*(↑(2:ℕ):ℝ) = 1/3 by norm_num,
    show (1/2:ℝ) = 1/3 + 1/6 by norm_num, Real.rpow_add p,Real.rpow_neg p.le]
  field_simp
  ring

end
end CoulombR3.Section4.Averages
