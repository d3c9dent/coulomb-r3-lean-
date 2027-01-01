import CoulombR12.InitialDetails.Dominated

/-! The same conditional moment constant works with either endpoint fixed, independently of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

def fee (F : ExtendedBackground) (A p : ℝ) :=
  F.Cf * (K A (radius F) ^ p * ∫ z in box (radius F), density p z)

lemma fee_nn (F : ExtendedBackground) (ha : 0 < A) (p : ℝ) :
    0 ≤ fee F A p := by
  have k : 0 ≤ K A (radius F) := by unfold K; positivity
  exact mul_nonneg F.hCf.le (mul_nonneg (Real.rpow_nonneg k p)
    (integral_nonneg (density_nn p)))

theorem row (F : ExtendedBackground) (N : ℝ) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : Pt) :
    (∫⁻ y, moment F N A p (x-y) ∂law F) ≤ ENNReal.ofReal (fee F A p) := by
  have k : 0 ≤ K A (radius F) := by unfold K; positivity
  refine (with_law F x _ (moment_meas F N A p)).trans ?_
  rw [fee,ENNReal.ofReal_mul F.hCf.le,ENNReal.ofReal_mul (Real.rpow_nonneg k p),
    ofReal_integral_eq_lintegral_ofReal (integral ht (radius F))
      (Eventually.of_forall (density_nn p))]
  exact mul_le_mul_right (volume_bound F N ha hp) _

lemma identity (F : ExtendedBackground) (n3 : 3 ≤ N) (A : ℝ) (z : Pt) :
    N*Real.log N * Start.weight F N A z = energy F N A z := by
  have a := log_pos_of_three_le n3
  have n : 0 < N := by linarith
  rw [Start.weight,mul_div_cancel₀ _ (by positivity)]

theorem both (F : ExtendedBackground) (n3 : 3 ≤ N) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : Pt) :
    (∫⁻ y, ENNReal.ofReal ((N*Real.log N * Start.weight F N A (x-y))^p) ∂law F) ≤
      ENNReal.ofReal (fee F A p) ∧
    (∫⁻ y, ENNReal.ofReal ((N*Real.log N * Start.weight F N A (y-x))^p) ∂law F) ≤
      ENNReal.ofReal (fee F A p) := by
  simp_rw [identity F n3,show ∀ y, energy F N A (y-x) = energy F N A (x-y) from
    fun y => by rw [←neg_sub x y,energy_neg]]
  exact ⟨row F N ha hp ht x,row F N ha hp ht x⟩

end
end CoulombR12.InitialDetails
