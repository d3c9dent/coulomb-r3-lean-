import CoulombR12.JumpDensity.Rate
import CoulombR3.Section2.RoughLongScales

/-! Uniform in the number of groups and tree size, for bad groups or bands with at most five good cuts. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ComparisonDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {N K L C D r R t b a η ρ T δ : ℝ}
set_option synthInstance.maxSize 8192

lemma five (ln : 0 ≤ L) (dp : 0 < δ) (q : ℝ) :
    (L^(2*q)*δ^(-(8:ℝ)))^5 * η^2 = L^(10*q)*(η^2*δ^(-(40:ℝ))) := by
  rw [mul_pow,← Real.rpow_mul_natCast ln,←Real.rpow_mul_natCast dp.le]
  rw [show 2*q*↑(5:ℕ) = 10*q by push_cast;ring,
    show -(8:ℝ)*↑(5:ℕ) = -40 by norm_num]
  ring

theorem cuts (q A D : ℝ) (an : 0 ≤ A) (dn : 0 ≤ D) :
    ∀ᶠ N : ℝ in atTop, ∀ (j k : ℕ) (C : ℝ), 0 ≤ C →
    let L := Real.log N
    let δ := roughDelta N
    let η := roughEta N
    C^k * (A*L^(2*q)*δ)^j ≤ C^k * δ^((j:ℝ)/2) ∧
    C^k * (D*((L^(2*q)*δ^(-(8:ℝ)))^5 * η^2))^j ≤ C^k * δ^((j:ℝ)/2) := by
  filter_upwards [rough_long_cost_with_logs A D (2*q) (10*q) an dn, eventually_ge_atTop (1:ℝ)]
    with n h hn j k C cn
  have np := zero_lt_one.trans_le hn
  have dp : 0 < roughDelta n := Real.rpow_pos_of_pos np _
  have ln := Real.log_nonneg hn
  have l : roughEta n = roughDelta n ^ (150:ℝ) := by
    simpa using ((JumpDensity.scales np).2.2.2.trans (Real.rpow_natCast _ 150).symm)
  have e : roughDelta n ^ ((j:ℝ)/2) = (roughDelta n ^ (1/2:ℝ))^j := by
    rw [←Real.rpow_mul_natCast dp.le]
    congr 1
    ring
  dsimp only
  rw [e,five ln dp q,l,← mul_assoc D]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.1 j) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.2 j) (by positivity)⟩

end
end CoulombR12.ComparisonDetails
