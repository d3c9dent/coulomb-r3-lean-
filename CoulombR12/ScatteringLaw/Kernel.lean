import CoulombR12.ScatteringLaw.Radial
import CoulombR12.ScatteringLaw.Average

/-! The unweighted contraction in velocity space and invariant pin weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

theorem unweighted {f : ℝ → ℝ≥0∞} (a : 0 ≤ A) (m : Measurable f) :
    (∫⁻ x : R3, f (Real.sqrt (‖x‖^2+A))) ≤ ∫⁻ x : R3, f ‖x‖ := by
  let g (r : ℝ) := f (Real.sqrt (r^2+A))
  change (∫⁻ x : R3, g ‖x‖) ≤ _
  rw [polar (show Measurable g by unfold g;fun_prop),polar m]
  apply mul_le_mul_right
  have h := radix a (fun t => ENNReal.ofReal t*f t)
  refine le_trans ?_ (h.trans ?_)
  · refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have b := mem_Ioi.mp hr
    have l : r ≤ Real.sqrt (r^2+A) := (Real.sqrt_sq b.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right a))
    unfold g
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((sq r).trans_le (mul_le_mul_of_nonneg_left l b.le))) _
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (mem_Ioi.mp hr).le,sq]

/-- The angular average is applied only after removing non-invariant
restrictions. The function tested against the resulting velocity is arbitrary. -/
def kernel (R : ℝ) (a : ℝ → ℝ≥0∞) (z : PhasePoint) :=
  if z.1 ≠ 0 ∧ ‖z.1‖ ≤ R then a ‖z.2‖ else 0

lemma kernel_meas {a : ℝ → ℝ≥0∞} (m : Measurable a) (R : ℝ) :
    Measurable (kernel R a) :=
  Measurable.ite (((measurable_fst (measurableSet_singleton (0:R3))).compl).inter
    (measurableSet_le measurable_fst.norm measurable_const)) (m.comp measurable_snd.norm)
    measurable_const

lemma kernel_rot (R : ℝ) (a : ℝ → ℝ≥0∞) (U : R3 ≃ₗᵢ[ℝ] R3) (z : PhasePoint) :
    kernel R a (Isometries.pair U U z) = kernel R a z := by
  simp [kernel,Isometries.act]

end
end CoulombR12.ScatteringLaw
