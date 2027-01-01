import CoulombR12.PathDetails.Lengths

/-! Summation over all tests before estimating the expected number of lists. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

lemma sum_scales {ι : Type*} [Fintype ι] (j : ℕ) (score : ι → ℝ)
    (np : 1 ≤ N) (bp : 0 < b) (dp : 0 ≤ D) (fit : K * D ≤ C)
    (count : (Fintype.card ι : ℝ) ≤ K * Real.log N ^ (j+1))
    (cost : ∀ i, score i ≤ D * N ^ (1/3:ℝ) / b) :
    N^j * (C * b^(2*j) * Real.sqrt b + ∑ i, b^(2*(j+1)) * score i) ≤
      C * (N*b^2)^j * (Real.sqrt b + Real.log N ^ (j+1) * b * N ^ (1/3:ℝ)) := by
  have p := zero_lt_one.trans_le np
  have u := Real.log_nonneg np
  have hs : (∑ i, score i) ≤ C * Real.log N ^ (j+1) * N ^ (1/3:ℝ) / b := by
    calc
      _ ≤ ∑ _ : ι, D * N ^ (1/3:ℝ) / b := Finset.sum_le_sum fun i _ => cost i
      _ = (Fintype.card ι : ℝ) * (D * N ^ (1/3:ℝ) / b) := by simp [nsmul_eq_mul]
      _ ≤ K * Real.log N ^ (j+1) * (D * N ^ (1/3:ℝ) / b) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = K * D * Real.log N ^ (j+1) * N ^ (1/3:ℝ) / b := by ring
      _ ≤ _ := by gcongr
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_mul,pow_mul,pow_succ]
  field_simp
  ring

theorem list_cost (C : ℝ) (j : ℕ) (hj : j+1 ≤ 300) :
    ∀ᶠ n : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (score : ι → ℝ) (D K : ℝ),
    0 ≤ D → K * D ≤ C → (Fintype.card ι : ℝ) ≤ K * Real.log n ^ (j+1) →
    (∀ i, score i ≤ D * n ^ (1/3:ℝ) / Fan.scale n) →
    n^j * (C * Fan.scale n^(2*j) * Real.sqrt (Fan.scale n) +
      ∑ i, Fan.scale n^(2*(j+1)) * score i) ≤
      C * (n*Fan.scale n^2)^j * (Real.sqrt (Fan.scale n) + Real.log n ^ (j+1) *
        Fan.scale n * n ^ (1/3:ℝ)) ∧
    C * (n * Fan.scale n ^ 2) ^ j *
      (Real.sqrt (Fan.scale n) + Real.log n ^ (j+1) * Fan.scale n * n ^ (1/3:ℝ)) ≤
      n ^ (-(1/7:ℝ)) := by
  filter_upwards [short_span C _ hj,eventually_ge_atTop (1:ℝ)]
    with n paid hn ι inst score D K dp fit count cost
  exact ⟨sum_scales j score hn (scale_pos (zero_lt_one.trans_le hn)) dp fit count cost,paid⟩

end
end CoulombR12.PathDetails
