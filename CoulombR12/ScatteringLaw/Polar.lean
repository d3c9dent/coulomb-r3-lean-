import Mathlib.MeasureTheory.Constructions.HaarToSphere
import CoulombR12.ScatteringLaw.Measurable

/-! Radial disintegration in dimension three, including infinite nonnegative test functions. -/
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

def area := (volume : Measure R3).toSphere univ

theorem polar {f : ℝ → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x : R3, f ‖x‖) =
      area * ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r^2)*f r := by
  have d : Module.finrank ℝ R3 = 3 := by simp [R3,finrank_euclideanSpace]
  let μ := (volume : Measure R3)
  calc
    _ = ∫⁻ x : ({(0:R3)}ᶜ : Set R3), f ‖x.val‖ ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ R3 - 1)) := by
      simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = _ := by
      rw [d,lintegral_prod (fun x : sphere (0:R3) 1 × Ioi (0:ℝ) => f x.2.val) (by fun_prop)]
      dsimp only
      rw [lintegral_const,mul_comm]
      change area * (∫⁻ r : Ioi (0:ℝ), f r.val ∂Measure.volumeIoiPow 2) = _
      rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul (g:=fun r : Ioi (0:ℝ) => f r.val) _
        (by fun_prop) (m.comp measurable_subtypeVal)]
      exact congrArg (area * ·) (lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r^2)*f r))

end
end CoulombR12.ScatteringLaw
