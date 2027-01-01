import CoulombR12.DensityDetails.Radial

/-! Simultaneous comparison for the three positive-time densities in R12 with all comparison constants explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DensityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

variable (F : Profile P i j)

def modelD (t : ℝ) := F.Q * F.Wscale / (F.h * (1+x F t)^3)
def modelW (t : ℝ) := F.logFactor * F.Wscale / (F.h * (1+x F t)^3)
def modelI (t : ℝ) := F.p * F.Q * F.Wscale / (F.h * (1+x F t)^2)

lemma exactD (t : ℝ) :
    modelD F t = (P.N * (F.p * (1+x F t))^3)⁻¹ := by
  have np := P.hN
  have pp := F.p_pos
  have qp := F.hQ
  have xp := x_nn F t
  unfold modelD Profile.Wscale Profile.h pulseAmp
  field_simp

lemma exactI (t : ℝ) :
    modelI F t = (P.N * (F.p * (1+x F t))^2)⁻¹ := by
  have np := P.hN
  have pp := F.p_pos
  have qp := F.hQ
  have xp := x_nn F t
  unfold modelI Profile.Wscale Profile.h pulseAmp
  field_simp

lemma exactW (t : ℝ) :
    modelW F t = F.logFactor / F.Q * modelD F t := by
  have qp := F.hQ
  unfold modelW modelD
  rw [← mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ qp.ne']

theorem main_interval (ht : t ∈ Icc 0 P.t₁) (hl : |t-F.tau| ≤ F.lag) :
    (modelD F t / F.C^3 ≤ (P.N * P.r i j t ^ 3)⁻¹ ∧
       (P.N * P.r i j t ^ 3)⁻¹ ≤ modelD F t / F.c^3) ∧
    (modelW F t / (F.qFactor * F.C^3) ≤ F.singularDensity t ∧
       F.singularDensity t ≤ F.qFactor * modelW F t / F.c^3) ∧
    (modelI F t / F.C^2 ≤ (P.N * P.r i j t ^ 2)⁻¹ ∧
       (P.N * P.r i j t ^ 2)⁻¹ ≤ modelI F t / F.c^2) := by
  have hp := F.logFactor_pos
  have qp := F.hQ
  have pp := F.qFactor_pos
  have d := compare F 3 ht hl
  have w := F.singular_density_compare t ht
  rw [exactW,exactD,exactI]
  refine ⟨d,⟨?_,?_⟩,compare F 2 ht hl⟩
  · refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left d.1
      (show 0 ≤ F.logFactor / F.Q / F.qFactor by positivity)) w.1)
    exact le_of_eq (by ring)
  · refine le_trans w.2 ((mul_le_mul_of_nonneg_left d.2 (by positivity)).trans ?_)
    exact le_of_eq (by ring)

end
end CoulombR12.DensityDetails
