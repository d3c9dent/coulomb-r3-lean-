import CoulombR12.ImpulseDetails.Maxima

/-! The actual force oscillation in terms of the position diameter, and its vanishing in the unrestricted case. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

theorem force_integral (S : GroupSystem k) :
    (∫ t in S.t₀..S.t₁, spread S.F t) ≤ S.L₀ * ∫ t in S.t₀..S.t₁, spread S.x t := by
  have i : IntervalIntegrable (spread S.x) volume S.t₀ S.t₁ := (spread_c S.hx_cont).intervalIntegrable_of_Icc S.ht
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on S.ht (spread_int S.hF_int) (i.const_mul _) ?_
  intro t ht
  exact above (mul_nonneg S.hL₀ (norm_nonneg _)) fun i j =>
    (S.hF_lip i j _ ht).trans (mul_le_mul_of_nonneg_left (below S.x i j t) S.hL₀)

theorem short (S : GroupSystem k) (hT : S.t₁-S.t₀ ≤ t) (p : 0 ≤ U)
    (h : ∀ i j, ∀ s ∈ S.J, S.r i j s ≤ 10*k*t*U) :
    S.L₀ * (∫ s in S.t₀..S.t₁, spread S.x s) ≤ 10*k*S.L₀*t^2*U := by
  have tn := (sub_nonneg.mpr S.ht).trans hT
  have i : IntervalIntegrable (spread S.x) volume S.t₀ S.t₁ := (spread_c S.hx_cont).intervalIntegrable_of_Icc S.ht
  have a := intervalIntegral.integral_mono_on S.ht i
    (intervalIntegrable_const (c:=10*(k:ℝ)*t*U)) (fun s hs => above (by positivity)
      fun i j => h i j s hs)
  rw [intervalIntegral.integral_const,smul_eq_mul] at a
  refine (mul_le_mul_of_nonneg_left (a.trans
    (mul_le_mul_of_nonneg_right hT (by positivity))) S.hL₀).trans_eq ?_
  ring

theorem free (S : GroupSystem k) (z : S.L₀ = 0) :
    (∫ s in S.t₀..S.t₁, spread S.F s) = 0 := by
  have h := force_integral S
  rw [z,zero_mul] at h
  exact h.antisymm (intervalIntegral.integral_nonneg S.ht fun _ _ => norm_nonneg _)

end
end CoulombR12.ImpulseDetails
