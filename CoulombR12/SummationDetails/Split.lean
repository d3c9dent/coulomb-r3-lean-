import CoulombR12.SummationDetails.Small

/-! The original two contributions with constants fixed independently of the finite set of sizes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SummationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open TreeDetails
variable {N m n : ℕ} {U z D C M x b P κ τ : ℝ} {I : ℕ → ℝ} {S : Finset ℕ}
set_option synthInstance.maxSize 8192

theorem split (paid : Pays N m C U M I S) (hN : 0 < N) (hm : 0 < m)
    (hc : 0 ≤ C) (hS : ∀ n ∈ S, n ≤ 101*m) (u : 0 ≤ U)
    (nn : ∀ n ∈ S, 0 ≤ I n) (hd : 0 ≤ D) (hdn : ∀ n ∈ S, I n ≤ D^n * (N:ℝ)^b)
    (hk : 0 < κ) (h1 : κ < 1) (kt : κ*Real.log (1+D) < τ) (P : ℝ) :
    (∑ n ∈ S, I n) ≤ (1+Real.log N)*(N:ℝ)^(b+τ/2) +
      price U (tilt M P κ * C) * (N:ℝ)^(-P) := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun n : ℕ => κ*Real.log N/2 ≤ (n:ℝ)),add_comm]
  refine add_le_add ?_ (tail paid hN hm hc hS u nn hk P)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sizes S hx h1)
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(b+τ/2)))
  rw [←nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨m,s⟩ := Finset.mem_filter.mp hn
  exact (hdn n m).trans (small hx hd kt (lt_of_not_ge s) b)

end
end CoulombR12.SummationDetails
