import CoulombR3.Section4.AveragesMean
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

lemma freq_l2 (m : MeasurableSet E) :
    MemLp (fun x => |frequency E x - ρ.real E|) 2 (copies ρ n) :=
  ((mean_l2 ((memLp_const (1:ℝ)).indicator m.nullMeasurableSet) n).sub
    (memLp_const _)).abs

lemma freq_sq (m : MeasurableSet E) :
    (∫ x, |frequency E x - ρ.real E| ∂copies ρ n)^2 ≤ ρ.real E / n := by
  let g := E.indicator fun _ => (1:ℝ)
  have h : MemLp g 2 ρ := (memLp_const _).indicator m.nullMeasurableSet
  have e : (∫ z, g z ∂ρ) = ρ.real E := integral_indicator_one m
  have w : g^2 = g := by ext z; simp only [Pi.pow_apply,g,indicator];split <;> norm_num
  have v := variance_le_expectation_sq h.aestronglyMeasurable
  rw [w,e] at v
  apply (square_mean (freq_l2 m)).trans
  simp only [sq_abs]
  have a := mean_second (n:=n) h
  rw [e] at a
  exact a.le.trans (div_le_div_of_nonneg_right v (by positivity))

lemma deviation_int (R : ℝ) (j : ℕ) :
    Integrable (deviation R j ρ) (copies ρ n) :=
  integrable_finsetSum (f:=fun i x => |frequency (cell (tag R j) i) x -
    ρ.real (cell (tag R j) i)|) _ fun i _ => (freq_l2 (tag_part R j i)).integrable (by norm_num)

lemma expected_cell (R : ℝ) (j : ℕ) :
    (∫ x, deviation R j ρ x ∂copies ρ n) ≤ ((2:ℝ)^j)^3/Real.sqrt n := by
  let d (i : Cube j) := ∫ x, |frequency (cell (tag R j) i) x -
    ρ.real (cell (tag R j) i)| ∂copies ρ n
  have eq : (∫ x, deviation R j ρ x ∂copies ρ n) = ∑ i, d i :=
    integral_finsetSum (f:=fun i x => |frequency (cell (tag R j) i) x -
      ρ.real (cell (tag R j) i)|) _ fun i _ => (freq_l2 (tag_part R j i)).integrable (by norm_num)
  rw [eq]
  have v := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) d
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,cubes,nsmul_eq_mul,mul_one] at v
  have b : (∑ i, d i ^ 2) ≤ 1/(n:ℝ) := by
    apply le_trans (Finset.sum_le_sum (fun i _ => freq_sq (ρ:=ρ) (n:=n) (tag_part R j i)))
    rw [←Finset.sum_div,cell_sum (tag_part R j),probReal_univ]
  apply le_of_sq_le_sq _ (by positivity)
  apply v.trans
  push_cast
  rw [div_pow,Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((2:ℝ)^j)^6)).trans_eq
  ring

end
end CoulombR3.Section4.Averages
