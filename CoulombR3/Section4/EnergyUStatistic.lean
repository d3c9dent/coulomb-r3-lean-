import CoulombR3.Section4.EnergyCovariance
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}

open ProbabilityTheory TreeVolume
variable {e f : Edge n}


lemma pot_scaled (n : ℕ) :
    (pot (n:=n)) = fun x => (1/2/(n:ℝ)^2)*(∑ e : Edge n, link e) x := by
  funext x
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  unfold pot link
  ring

lemma pot_l2 (B : ExtendedBackground) (n : ℕ) :
    MemLp pot 2 (samples B (Fin n)) := by
  rw [pot_scaled n]
  exact (memLp_finsetSum' Finset.univ (fun i _ => (link_l2 B i).1)).const_mul _

theorem pot_var (B : ExtendedBackground) (n : ℕ) :
    variance pot (samples B (Fin n)) ≤ momentCap B 2 / n := by
  rw [pot_scaled n,variance_const_mul]
  apply (mul_le_mul_of_nonneg_left (variance_links B n) (sq_nonneg _)).trans_eq
  by_cases h : (n:ℝ) = 0
  · simp [h]
  field_simp
  norm_num

lemma link_mean (B : ExtendedBackground) (e : Edge n) :
    (∫ x, link e x ∂samples B (Fin n)) =
      2*potF B 0 - same e.1 e.2*(2*potF B 0) := by
  by_cases h : e.1 = e.2
  · simp [diag _ _ h,same,h]
  have m := moved (pair_pick B h) pe_meas
  rw [same,ite_eq_right (Ne.symm h),zero_mul,sub_zero,potF,←mul_assoc]
  norm_num
  exact m

theorem pot_expectation (B : ExtendedBackground) (n : ℕ) [NeZero n] :
    (∫ x, pot x ∂samples B (Fin n)) = potF B 0 - potF B 0/n := by
  rw [pot_scaled n,integral_const_mul]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => (link_l2 B i).1.integrable (by norm_num)]
  simp_rw [link_mean]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_mul]
  simp [same]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

end
end CoulombR3.Section4.Energy
