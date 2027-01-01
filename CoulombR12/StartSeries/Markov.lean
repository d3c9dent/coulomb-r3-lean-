import CoulombR12.StartSeries.Expectation

/-! A simultaneous threshold event for all ranks, without having to choose a maximizing rank measurably. -/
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
    {a : Leaves.Kernel μ} {E : Set (Fin n → PhasePoint)}
    {Z : (Fin n → PhasePoint) → ℕ → ℝ} {δ : ℝ} {K : ℕ}

def bad (E : Set (Fin n → PhasePoint)) (k K : ℕ) (δ : ℝ)
    (Z : (Fin n → PhasePoint) → ℕ → ℝ) :=
  E ∩ {y | ∃ j ≤ k, (n:ℝ)^(rankThreshold K δ j) ≤ Z y j}

theorem markov (h : ∀ y ∈ E, Paid a k y (Z y)) (hn : 1 < (n:ℝ)) (hc : 0 ≤ C)
    (p : a.price ≤ ENNReal.ofReal (C/(n*Real.log n)))
    (fit : 2*labelRate k*C ≤ Real.log n) (hk : 2 ≤ Opening.rate*K) (hd : δ ≤ 1/10) :
    Leaves.iid μ (Fin n) (bad E k K δ Z) ≤
      ENNReal.ofReal (graphFee k*n/(n:ℝ)^(1+δ)) ∧
    graphFee k*n/(n:ℝ)^(1+δ) = graphFee k*(n:ℝ)^(-δ) := by
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have f : labelRate k * n * (C/(n*Real.log n)) ≤ 1/2 := by field_simp; linarith
  have e : graphFee k*n/(n:ℝ)^(1+δ) = graphFee k*(n:ℝ)^(-δ) := by
    rw [Real.rpow_add np,Real.rpow_one,Real.rpow_neg np.le]
    field_simp
  refine ⟨?_,e⟩
  rw [e]
  refine (measure_mono ?_).trans (Leaves.probability a hn.le k (by positivity) p f δ)
  rintro y ⟨hy,j,hj,q⟩
  apply le_trans _ (h y hy j hj)
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow_of_exponent_le hn.le (Opening.lower hk hd j)).trans ?_
  rw [Real.rpow_add np,mul_comm]
  exact mul_le_mul_of_nonneg_left q (by positivity)

end
end CoulombR12.StartSeries
