import CoulombR12.EncounterMoment.Split

/-! The product r̂ q̂ is evaluated at t₊. After the split, the initial contribution is exactly 1/(A₀ L N). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.EncounterMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {k : ℕ} {P : TestGroup k} {i j : Fin k}
  {s b a T A r q C N d L : ℝ}
set_option synthInstance.maxSize 8192

lemma dates (P : TestGroup k) : P.J = Icc 0 P.t₁ := by
  simp [GroupSystem.J,P.ht₀]

lemma duration (P : TestGroup k) : 0 ≤ P.t₁ := by rw [←P.ht₀];exact P.ht

lemma positive_r (ij : P.sim i j) (t) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r i j t :=
  P.hsep i j ij.1 ij.2 t (by rw [P.ht₀];exact ht)

lemma positive_q (ij : P.sim i j) (t) (ht : t ∈ Icc 0 P.t₁) : 0 < P.qScale i j t :=
  P.qScale_pos ij (by rw [dates];exact ht)

lemma radius_cont (P : TestGroup k) (i j : Fin k) :
    ContinuousOn (P.r i j) (Icc 0 P.t₁) := by
  rw [←dates]
  exact ((P.hx_cont i).sub (P.hx_cont j)).norm

lemma scale_cont (ij : P.sim i j) :
    ContinuousOn (P.qScale i j) (Icc 0 P.t₁) := by
  rw [←dates]
  exact P.qScale_continuousOn ij

def integrand (P : TestGroup k) (i j : Fin k) (T t : ℝ) :=
  P.pulseWeightDensity i j T t * (P.r i j t * P.qScale i j t)^2

def moment (P : TestGroup k) (i j : Fin k) (T a A : ℝ) :=
  ∫⁻ t, ENNReal.ofReal ((P.r i j (max t 0) * P.qScale i j (max t 0))^2)
    ∂P.pulseWeightMeasure i j T a A

theorem product (ij : P.sim i j) (tp : 0 < T) (ap : 0 < a) (hp : 0 < A) :
    moment P i j T a A = ENNReal.ofReal ((A*Real.log P.N)⁻¹ *
      (1/P.N + ∫ t in Icc 0 P.t₁, integrand P i j T t)) := by
  have u := left_mem_Icc.mpr (duration P)
  have rp := positive_r ij 0 u
  have qp := positive_q ij 0 u
  have np := P.hN
  have lp := log_pos_of_three_le P.hN3
  have bp : 0 < P.pulseInitialWindow i j a := lt_min ap (div_pos rp qp)
  have cn := P.pulseWeightDensity_continuousOn i j P.ht₀ ij (positive_r ij) T
  have e := split (duration P) bp
    (show 0 ≤ (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ by positivity)
    cn ((radius_cont P i j).mul (scale_cont ij))
    (fun t h => P.pulseWeightDensity_nonneg i j h (positive_r ij) tp P.hN3)
  have r : (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ * (P.r i j 0 * P.qScale i j 0)^2 =
      1 / P.N := by field_simp
  simp only [Pi.mul_apply,r] at e
  unfold moment GroupSystem.pulseWeightMeasure
  rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (by positivity)]
  exact congrArg (fun x => ENNReal.ofReal ((A * Real.log P.N)⁻¹) * x) e

end
end CoulombR12.EncounterMoment
