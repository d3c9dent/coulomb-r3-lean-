import CoulombR12.PermutationDetails.Average

/-! Compute the exact conditional mean for a particular ordered pair without treating collisions or zero coordinates as a separate event. -/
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

lemma diag_zero (x : State n) (j : Fin n) : avg (readPair x j j) = 0 := by
  simp [readPair,avg,pe]

lemma row (x : State n) (d : i ≠ j) (l : Fin n) :
    (∑ k, avg (readPair x l k)) = ((n:ℝ)-1)*avg (readPair x i j) := by
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ l),diag_zero,zero_add]
  have a := l.isLt
  rw [Finset.sum_congr rfl (g:=fun _ => avg (readPair x i j))
    (fun k mk => equal x (Finset.mem_erase.mp mk).1.symm d),Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]

theorem count (x : State n) (d : i ≠ j) :
    ∑ l, ∑ k, pe (x l) (x k) = n*((n:ℝ)-1)*avg (readPair x i j) := by
  have b (σ : Shuffles n) :
      (∑ l, ∑ k, readPair x l k σ) = ∑ l, ∑ k, pe (x l) (x k) := by
    have r (l : Fin n) : (∑ k, readPair x l k σ) =
        ∑ k, pe (x (σ l)) (x k) := Equiv.sum_comp σ (fun k => pe (x (σ l)) (x k))
    simp_rw [r]
    exact Equiv.sum_comp σ (fun l => ∑ k, pe (x l) (x k))
  have h : avg (fun σ : Shuffles n => ∑ l, ∑ k, readPair x l k σ) =
      ∑ l, ∑ k, pe (x l) (x k) := by simp_rw [b];exact constant n _
  rw [← h, sum (fun l σ => ∑ k, readPair x l k σ)]
  simp_rw [sum (fun k => readPair x _ k),row x d]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem price (x : State n) (d : i ≠ j) :
    avg (readPair x i j) = 2*n*pot x/((n:ℝ)-1) := by
  have a := i.isLt
  have b := j.isLt
  have q : 2 ≤ (n:ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have c : 0 < (n:ℝ) := by linarith
  have t : 0 < (n:ℝ)-1 := by linarith
  rw [pot,count x d]
  field_simp

end
end CoulombR12.PermutationDetails
