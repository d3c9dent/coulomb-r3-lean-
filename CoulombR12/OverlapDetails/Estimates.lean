import CoulombR12.OverlapDetails.Norm

/-! Exact constants for the cross term and for the square with radius four times the input radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OverlapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section2.Background
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (R p : ℝ) (M : Measure X) [IsFiniteMeasure M]

lemma comparison (hp : 0 < p) :
    (M.prod (pairs R)).real (common F G p) ≤
      64*unitBallVolumeR3*p^3 * normTwo F R p M * normTwo G R p M := by
  have a := schwarz F G R p M hp
  rw [scale_eq,integral_div] at a
  have t := (joint F G R p M hp).1.trans ((div_le_iff₀ (pow_pos (positive p hp) 2)).mp a)
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hp 3) unit_pos)
  refine t.trans_eq ?_
  unfold doubleVolume
  ring

theorem square (hp : 0 < p) :
    (normTwo F R p M)^2 * doubleVolume p ≤
      (M.prod (pairs R)).real (common F F (4*p)) := by
  have b : 0 ≤ ∫ a, smoothDensity F R p a * smoothDensity F R p a ∂M.prod volume :=
    integral_nonneg fun _ => mul_self_nonneg _
  rw [two F R p M hp,Real.sq_sqrt b,scale_eq,integral_div]
  have h := (joint F F R p M hp).2
  apply le_of_mul_le_mul_right _ (positive p hp)
  rw [mul_assoc _ (doubleVolume p),←sq,div_mul_cancel₀ _ (pow_pos (positive p hp) 2).ne']
  exact h

theorem squared (hp : 0 < p) :
    (normTwo F R p M)^2 ≤
      ((2*p)^3*unitBallVolumeR3)⁻¹ * (M.prod (pairs R)).real (common F F (4*p)) := by
  rw [←doubleVolume,mul_comm,←div_eq_mul_inv,le_div_iff₀ (positive p hp)]
  exact square F R p M hp

end
end CoulombR12.OverlapDetails
