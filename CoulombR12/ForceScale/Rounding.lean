import CoulombR12.ForceScale.Basic

/-! The dyadic list covers all prefixes, and the upper tail of the trace sum is absorbed at the bottom scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}
open ForceSecant

theorem rounding (hγpos : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, 1 / probeH N + Real.log 2 ≤ γ * probeLog N := by
  have h1 : ∀ᶠ N : ℕ in atTop, (2 / γ) ^ 5 ≤ probeLog N := logs.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ N : ℕ in atTop, 2 * Real.log 2 / γ ≤ probeLog N := logs.eventually (eventually_ge_atTop _)
  filter_upwards [large, h1, h2] with N ⟨_, hL2⟩ hL1 hL2'
  have hLpos : 0 < probeLog N := by linarith
  have h15 : 2 / γ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have h1h : 1 / probeH N ≤ (γ / 2) * probeLog N := by
    unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
    have hL1eq : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h15 (mul_nonneg (by positivity : 0 ≤ γ / 2) (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ)))
    calc (probeLog N) ^ (4 / 5 : ℝ)
        = ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (2 / γ) := by field_simp [ne_of_gt hγpos]
      _ ≤ ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (probeLog N) ^ (1 / 5 : ℝ) := hmul
      _ = (γ / 2) * probeLog N := by rw [mul_assoc, hL1eq]
  have hlog2 : Real.log 2 ≤ (γ / 2) * probeLog N := by
    have := mul_le_mul_of_nonneg_left hL2' (by positivity : 0 ≤ γ / 2)
    have heq : (γ / 2) * (2 * Real.log 2 / γ) = Real.log 2 := by field_simp [ne_of_gt hγpos]
    linarith
  linarith

theorem trace_price (B : VlasovBackground) (β γ C : ℝ)
    (bp : 0 < β) (bg : β < γ) (cp : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      bulkTraceConst B β * Real.sqrt (probeLog n / n) *
        (Real.exp (2*C)*probeLog n * (n:ℝ)^(β/2)) ≤ R * probeLog n * Real.sqrt (probeH n) := by
  obtain ⟨k,h⟩ := bulk_strongTerm_absorption (A₀:=1) (C:=1)
    bp bg zero_le_one cp (bulkTraceConst_pos B β).le one_pos
  filter_upwards [eventually_ge_atTop k] with n hn
  intro R low
  simpa only [one_mul] using h n hn R low

end
end CoulombR12.ForceScale
