import CoulombR12.StartSeries.Mean

/-! Initial expected sum over the full rank range, with the exact polynomial and reciprocal logarithm visible. -/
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

def average (μ : Measure PhasePoint) (n k : ℕ) (E : Set (Fin n → PhasePoint))
    (Z : (Fin n → PhasePoint) → ℕ → ℝ) :=
  ∫⁻ y, E.indicator (fun x => ENNReal.ofReal (total n k (Z x))) y ∂Leaves.iid μ (Fin n)

theorem all_ranks (h : ∀ y ∈ E, Paid a k y (Z y)) (hn : 1 ≤ (n:ℝ)) (hc : 0 ≤ C)
    (p : a.price ≤ ENNReal.ofReal C) (fit : labelRate k * n * C ≤ 1/2) :
    average μ n k E Z ≤ ENNReal.ofReal (charge k * n * series k (Real.exp 1*n*C)) := by
  have nn : 0 ≤ (k:ℝ)+1 := by positivity
  rw [charge,mul_assoc (k+1:ℝ) (factor k) (n:ℝ),mul_assoc (k+1:ℝ),ENNReal.ofReal_mul nn]
  refine le_trans ?_ (mul_le_mul_right (mean a hn k hc p fit) _)
  rw [←lintegral_const_mul _ (Leaves.cover_meas a (Fin n) k)]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    exact total_le (h y hy)
  rw [indicator_of_notMem hy]
  exact bot_le

theorem logarithmic (h : ∀ y ∈ E, Paid a k y (Z y)) (hn : 1 < (n:ℝ)) (hc : 0 ≤ C)
    (p : a.price ≤ ENNReal.ofReal (C/(n*Real.log n)))
    (fit : 2*labelRate k*C ≤ Real.log n) :
    average μ n k E Z ≤ ENNReal.ofReal (charge k*n*series k (Real.exp 1*C/Real.log n)) ∧
    charge k*n*series k (Real.exp 1*C/Real.log n) ≤ 2*charge k*n := by
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have c : 0 ≤ C/(n*Real.log n) := by positivity
  have f : labelRate k * n * (C/(n*Real.log n)) ≤ 1/2 := by field_simp; linarith
  have z := all_ranks h hn.le c p f
  rw [show Real.exp 1*n*(C/(n*Real.log n)) = Real.exp 1*C/Real.log n by field_simp] at z
  have g : 4^k*(Real.exp 1*C/Real.log n) ≤ 1/2 := by
    unfold labelRate at fit
    field_simp
    linarith
  have b := (bounds (by positivity) g).2
  have u : 0 ≤ charge k := mul_nonneg (by positivity) (factor_pos _).le
  exact ⟨z,(mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ charge k*n)).trans
    (le_of_eq (by ring))⟩

end
end CoulombR12.StartSeries
