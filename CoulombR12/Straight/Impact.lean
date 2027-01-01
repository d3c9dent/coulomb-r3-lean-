import CoulombR12.Straight.Vector

/-! Impact parameter dependence of both exact integrals in physical units. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Straight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval ContDiff
variable {n : ℕ} {t u b r d w N : ℝ} {p v : R3}

/-- The two distinct scales appearing in the comparison of a passage
and its derivative. Both integrals are absolutely convergent. -/
theorem passage (h : ⟪p,v⟫ = 0) (bp : 0 < ‖p‖) (wp : 0 < ‖v‖) (N : ℝ) :
    Integrable (fun t : ℝ => coulombK (p+t • v)) ∧
    Integrable (fun t : ℝ => (‖p+t • v‖^3)⁻¹) ∧
    (1/N) • (∫ t : ℝ, coulombK (p+t • v)) = (2/(N*‖v‖*‖p‖^2)) • p ∧
    (∫ t : ℝ, 1/(N*‖p+t • v‖^3)) = 2/(N*‖v‖*‖p‖^2) := by
  refine ⟨absolute h bp wp,?_,?_,?_⟩
  · simp_rw [norm_eq h]
    exact integrable bp wp
  · rw [impulse h bp wp,←mul_smul]
    congr 1
    ring
  simp_rw [one_div,mul_inv,norm_eq h,integral_const_mul]
  change N⁻¹ * (∫ t, coeff ‖p‖ ‖v‖ t) = _
  rw [coefficient bp wp]
  ring

lemma impulse_norm (h : ⟪p,v⟫ = 0) (bp : 0 < ‖p‖) (wp : 0 < ‖v‖) (np : 0 < N) :
    ‖(1/N) • (∫ t : ℝ, coulombK (p+t • v))‖ = 2/(N*‖v‖*‖p‖) := by
  rw [(passage h bp wp N).2.2.1,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

end
end CoulombR12.Straight
