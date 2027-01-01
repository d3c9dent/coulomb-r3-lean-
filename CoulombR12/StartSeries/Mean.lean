import CoulombR12.StartSeries.Count

/-! Summing all charges before the final test costs at most k+1 copies of the leaf envelope. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StartSeries
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
variable {n k j : ℕ} {C D L : ℝ}
set_option synthInstance.maxSize 8192

variable {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

theorem mean (a : Leaves.Kernel μ) (hn : 1 ≤ (n:ℝ)) (k : ℕ)
    (hc : 0 ≤ C) (p : a.price ≤ ENNReal.ofReal C)
    (fit : labelRate k * n * C ≤ 1/2) :
    (∫⁻ x, Leaves.cover a (Fin n) k x ∂Leaves.iid μ (Fin n)) ≤
      ENNReal.ofReal (factor k * n * series k (Real.exp 1 * n * C)) := by
  have t := count_records (Fin n) k hc
  rw [Fintype.card_fin] at t
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (t.trans (count n k hn hc fit)))
  have mr (u : Record (Fin n) k) : Measurable (Leaves.record a u) := a.product_meas _ _
  unfold Leaves.cover
  rw [lintegral_finsetSum _ (fun u _ => mr u),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hc _)]
  apply Finset.sum_le_sum
  intro u _
  rw [ENNReal.ofReal_pow hc]
  exact (Leaves.bill a u).trans (pow_le_pow_left₀ bot_le p _)

def charge (k : ℕ) := ((k:ℝ)+1)*factor k

def total (n k : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (k+1), (n:ℝ)^(Opening.rate*j)*f j

def Paid (a : Leaves.Kernel μ) (k : ℕ) (y : Fin n → PhasePoint) (f : ℕ → ℝ) :=
  ∀ j ≤ k, ENNReal.ofReal ((n:ℝ)^(Opening.rate*j)*f j) ≤ Leaves.cover a (Fin n) k y

lemma ofReal_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ j ∈ s, f j) ≤ ∑ j ∈ s, ENNReal.ofReal (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl ih)

omit [IsProbabilityMeasure μ] in
lemma total_le {a : Leaves.Kernel μ} {y : Fin n → PhasePoint} {f : ℕ → ℝ}
    (h : Paid a k y f) :
    ENNReal.ofReal (total n k f) ≤ ENNReal.ofReal ((k:ℝ)+1) * Leaves.cover a (Fin n) k y := by
  refine (ofReal_sum _ _).trans ?_
  refine (Finset.sum_le_sum (fun j m => h j (Nat.le_of_lt_succ (Finset.mem_range.mp m)))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,ENNReal.ofReal_add (by positivity) (by norm_num)]
  simp

end
end CoulombR12.StartSeries
