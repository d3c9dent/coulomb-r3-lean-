import CoulombR12.ShortTwo.Square

/-! The two long arms use a common weighted Cauchy–Schwarz inequality. No finiteness of the measure or density is required for the extended-valued bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g₁ g₂ : Ω → ℝ≥0∞}

theorem cross (m : Measurable f) (u : Measurable g₁) (v : Measurable g₂) :
    (∫⁻ z, f z * g₁ z * g₂ z ∂ν) ≤
      (∫⁻ z, f z * g₁ z ^ 2 ∂ν)^((1:ℝ)/2) *
        (∫⁻ z, f z * g₂ z ^ 2 ∂ν)^((1:ℝ)/2) := by
  have cc : Real.HolderConjugate (2:ℝ) 2 := by constructor <;> norm_num
  have a (z : Ω) (x : ℝ≥0∞) : (f z ^ ((1:ℝ)/2) * x) ^ (2:ℝ) = f z * x^2 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν cc
    (f:=fun z => f z ^ ((1:ℝ)/2) * g₁ z) (g:=fun z => f z ^ ((1:ℝ)/2) * g₂ z)
    ((m.pow_const ((1:ℝ)/2)).mul u).aemeasurable
    ((m.pow_const ((1:ℝ)/2)).mul v).aemeasurable
  simp_rw [a] at h
  refine le_trans (le_of_eq ?_) h
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num [mul_assoc]

theorem cauchy (m : Measurable f) (u : Measurable g₁) (v : Measurable g₂)
    (x : (∫⁻ z, f z * g₁ z ^ 2 ∂ν) ≤ L₀) (y : (∫⁻ z, f z * g₂ z ^ 2 ∂ν) ≤ L₀) :
    (∫⁻ z, f z * g₁ z * g₂ z ∂ν) ≤ L₀ := by
  refine (cross m u v).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow x (by norm_num)) (ENNReal.rpow_le_rpow y (by norm_num))).trans_eq ?_)
  rw [←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

end
end CoulombR12.ArmsDetails
