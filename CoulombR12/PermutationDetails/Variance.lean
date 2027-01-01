import CoulombR12.PermutationDetails.Jensen

/-! Conditional Jensen with the centred pair mean gives the population variance estimate, with the exact finite-n scaling (n−1)/(2n). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PermutationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3
open CoulombR3.Section4.Energy (pe pot link Edge same diag link_m link_nn)
open CoulombR3.Section4.Matching (mean)
open CoulombR3.Section4.Averages (copies mean_second mean_l2 mean_integral)
open CoulombR3.Section4.Marginal (group block Partition group_preserve)
open ProbabilityTheory
variable {n m : ℕ} {x : State n} {i j l k : Fin n} {B : IntervalBackground} {p C : ℝ}
set_option linter.unusedSectionVars false

open CoulombR3.Section4.Energy (pot_m)

theorem conditional_variance (B : IntervalBackground) (hn : 2 ≤ n) :
    (∫ x, (2*n*pot x/((n:ℝ)-1)-2*Energy.potF B 0)^2 ∂samples B (Fin n)) ≤
      Energy.momentCap B 2 / ((n/2:ℕ):ℝ) := by
  refine (jensen (fun σ x => (observed x σ-2*Energy.potF B 0)^2)
    (f:=fun x : State n => (2*n*pot x/((n:ℝ)-1)-2*Energy.potF B 0)^2)
    (by have := pot_m n;fun_prop) (fun _ => sq_nonneg _) ?_ ?_).2
  · intro x
    rw [←conditional hn x]
    exact square _ _
  intro σ
  obtain ⟨_,z,e⟩ := statistics B hn σ
  have q : MemLp (fun x => observed x σ-2*Energy.potF B 0) 2 (samples B (Fin n)) :=
    z.sub (memLp_const _)
  refine ⟨q.integrable_sq,?_⟩
  rw [e]
  exact div_le_div_of_nonneg_right (Energy.link_l2 B pair).2 (by positivity)

theorem variance_bound (B : IntervalBackground) (hn : 2 ≤ n) :
    variance pot (samples B (Fin n)) ≤ Energy.momentCap B 2 / n := by
  have n₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have nn : 0 < (n:ℝ)-1 := by linarith
  have k : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n/2)
  let : NeZero n := ⟨by omega⟩
  have a := conditional_variance B hn
  have h (x : State n) : (pot x - (Energy.potF B 0-Energy.potF B 0/n))^2 =
      (((n:ℝ)-1)/(2*n))^2 * (2*n*pot x/((n:ℝ)-1)-2*Energy.potF B 0)^2 := by
    rw [←mul_pow]
    congr 1
    field_simp
  rw [variance_eq_integral (pot_m n).aemeasurable,Energy.pot_expectation]
  simp_rw [h]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
  rw [←mul_div_assoc,mul_comm _ (Energy.momentCap B 2),mul_div_assoc,div_eq_mul_one_div _ (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Energy.cap_one B _))
  have b : (n:ℝ) ≤ 4*((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 4*(n/2))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left b np.le]

end
end CoulombR12.PermutationDetails
