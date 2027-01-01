import CoulombR12.LimitDetails.Expected

/-! The intermediate sum of the six-dimensional discrepancy bound, at an explicit dyadic resolution tied to N, for the squared Wasserstein distance. -/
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

def mesh (N : ℝ) (m : ℕ) :=
  (((2:ℝ)^m)^2)⁻¹ + N^(-(1/2:ℝ)) *
    ∑ i ∈ Finset.range m, (((2:ℝ)^(i+1))^2)⁻¹ * ((2:ℝ)^(i+1))^3

theorem normalized (np : 0 < (n:ℝ)) (R : ℝ) (m : ℕ) :
    budget R n m ≤ 384 * R^2 * mesh n m := by
  rw [mesh,mul_add,add_comm,budget,Real.rpow_neg np.le,← Real.sqrt_eq_rpow,
    ← mul_assoc,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · unfold scale
    rw [pow_succ]
    exact le_of_eq (by field_simp;ring)
  unfold scale
  field_simp
  nlinarith [sq_nonneg R]

theorem size (np : 1 ≤ (n:ℝ)) :
    ∃ m : ℕ, (n:ℝ)^(1/6:ℝ) ≤ 2^m ∧ (2:ℝ)^m ≤ 2*(n:ℝ)^(1/6:ℝ) ∧
      mesh n m ≤ 5*(n:ℝ)^(-(1/3:ℝ)) := by
  have p := zero_lt_one.trans_le np
  obtain ⟨m,a,b⟩ := cut (Real.one_le_rpow np (by norm_num : (0:ℝ) ≤ 1/6))
  refine ⟨m,a,b,?_⟩
  have g : (∑ i ∈ Finset.range m, (((2:ℝ)^(i+1))^2)⁻¹ * ((2:ℝ)^(i+1))^3) =
      2 * ((2:ℝ)^m-1) := by
    rw [← show (∑ i ∈ Finset.range m, (2:ℝ)^i) = 2^m-1 by
      rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)];norm_num,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    field_simp
    rw [pow_succ,mul_comm]
  have low : (((2:ℝ)^m)^2)⁻¹ ≤ (n:ℝ)^(-(1/3:ℝ)) := by
    rw [Real.rpow_neg p.le,←show ((n:ℝ)^(1/6:ℝ)) ^ (2:ℕ) = (n:ℝ)^(1/3:ℝ) by
      rw [← Real.rpow_mul_natCast p.le];norm_num]
    gcongr
  rw [mesh,g]
  have last : (n:ℝ)^(-(1/2:ℝ))*(2*((2:ℝ)^m-1)) ≤
      4*(n:ℝ)^(-(1/3:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (show 2*((2:ℝ)^m-1) ≤ 4*(n:ℝ)^(1/6:ℝ) by
      linarith only [b]) (by positivity : 0 ≤ (n:ℝ)^(-(1/2:ℝ)))).trans_eq ?_
    rw [mul_left_comm,←Real.rpow_add p]
    norm_num
  linarith only [low,last]

theorem empirical (B : IntervalBackground) (n : ℕ) [NeZero n] :
    ∃ m : ℕ, (n:ℝ)^(1/6:ℝ) ≤ 2^m ∧ (2:ℝ)^m ≤ 2*(n:ℝ)^(1/6:ℝ) ∧
      (∫ x, Averages.initialD B x ∂samples B (Fin n)) ≤ 384 * B.C0^2 * mesh n m ∧
      mesh n m ≤ 5*(n:ℝ)^(-(1/3:ℝ)) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m,a,b,c⟩ := size np
  refine ⟨m,a,b,?_,c⟩
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  have v := Quadratic.supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩
  rw [integral_congr_ae (Averages.D_ae B n)]
  exact (expected v (zero_lt_one.trans_le B.hC0) m).trans
    (normalized (zero_lt_one.trans_le np) _ _)

end
end CoulombR12.LimitDetails
