import CoulombR12.KernelDetails.Integrated

/-! A two-variable L² integral bound from Tonelli and Cauchy–Schwarz, without finiteness assumptions on either side. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

theorem minkowski {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (G : X → Y → ℝ≥0∞) (m : Measurable (uncurry G)) :
    ∫⁻ x, (∫⁻ t, G x t ∂ν)^2 ∂μ ≤
      (∫⁻ t, (∫⁻ x, G x t ^ 2 ∂μ)^(1/2:ℝ) ∂ν)^2 := by
  let K (x : X) (z : Y × Y) := G x z.1 * G x z.2
  have j : Measurable (uncurry K) :=
    (m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (m.comp (measurable_fst.prodMk measurable_snd.snd))
  let Φ (t : Y) := (∫⁻ x, G x t ^ 2 ∂μ) ^ (1/2:ℝ)
  have u : Measurable Φ :=
    (show Measurable (fun z : X × Y => G z.1 z.2 ^ 2) from m.pow_const 2).lintegral_prod_left'.pow_const _
  have e (x : X) : (∫⁻ t, G x t ∂ν)^2 = ∫⁻ z, K x z ∂ν.prod ν := by
    rw [sq]
    have n : Measurable (G x) := m.of_uncurry_left
    exact (lintegral_prod_mul n.aemeasurable n.aemeasurable).symm
  simp_rw [e]
  rw [lintegral_lintegral_swap (f:=K) j.aemeasurable]
  refine le_trans ?_ ((lintegral_prod_mul (μ:=ν) (ν:=ν) u.aemeasurable
    u.aemeasurable).trans (sq _).symm).le
  apply lintegral_mono
  rintro ⟨s,t⟩
  have a : Measurable (fun x => G x s) := m.of_uncurry_right
  have b : Measurable (fun x => G x t) := m.of_uncurry_right
  have h : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  simpa only [K,Φ,Pi.mul_apply,ENNReal.rpow_two] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ h a.aemeasurable b.aemeasurable

end
end CoulombR12.KernelDetails
