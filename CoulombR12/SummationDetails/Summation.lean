import CoulombR12.SummationDetails.Split
import CoulombR12.Route.Rates

/-! Uniform asymptotic absorption for every choice of the size array after the thresholds have been fixed. -/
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

theorem absorb (b : ℝ) (ht : 0 < τ) (hp : |b|+1 < P) {A : ℝ} (a : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      (1+Real.log n)*(n:ℝ)^(b+τ/2) + A*(n:ℝ)^(-P) ≤ (n:ℝ)^(b+τ) := by
  have e : -P < b+τ := by linarith [neg_le_abs b]
  have d : b+τ/2 < b+τ := by linarith
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (Route.absorb 4 1 (by norm_num) d),
    tendsto_natCast_atTop_atTop.eventually (Route.absorb (2*A) 0 (by positivity) e)]
      with n n₃ h₁ h₂
  have u : (3:ℝ) ≤ n := by exact_mod_cast n₃
  rw [Real.rpow_one] at h₁
  rw [Real.rpow_zero,mul_one] at h₂
  have q := mul_le_mul_of_nonneg_right (one_lt_log_of_three_le u).le
    (by positivity : (0:ℝ) ≤ (n:ℝ)^(b+τ/2))
  linarith only [h₁,h₂,q]

theorem summation (u : 0 ≤ U) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : 0 < τ) (hp : |b|+1 < P) (M : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ κ*Real.log (1+D) < τ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (S : Finset ℕ) (I : ℕ → ℝ),
      0 < m → (∀ j ∈ S, j ≤ 101*m) → (∀ j ∈ S, 0 ≤ I j) →
      Pays n m C U M I S → (∀ j ∈ S, I j ≤ D^j * (n:ℝ)^b) →
      (∑ j ∈ S, I j) ≤ (1+Real.log n)*(n:ℝ)^(b+τ/2) +
        price U (tilt M P κ * C) * (n:ℝ)^(-P) ∧
      (1+Real.log n)*(n:ℝ)^(b+τ/2) + price U (tilt M P κ * C) * (n:ℝ)^(-P)
        ≤ (n:ℝ)^(b+τ) := by
  obtain ⟨k,hk,h1,kt⟩ := cutoff hd ht
  refine ⟨k,hk,h1,kt,?_⟩
  have a := price_nn u (mul_nonneg (zero_le_one.trans (large M P hk).1.le) hc)
  filter_upwards [eventually_gt_atTop 0,absorb b ht hp a]
    with n hn fee m S I hm hs nn paid dn
  exact ⟨split paid hn hm hc hs u nn hd dn hk h1 kt P,fee⟩

end
end CoulombR12.SummationDetails
