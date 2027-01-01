import CoulombR12.ScatteringLaw.Disintegrate

/-! Three-dimensional absolute continuity for both velocity measures, uniformly for both signs. -/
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

variable {f : R3 → ℝ≥0∞}

/-- Domination for du/|u| with the exact cost of imposing a speed floor.
The floor is on the scattered speed, so this allows arbitrarily small |u|. -/
theorem weighted (R : ℝ) (hn : 0 < N) (k : Bool) (h : 0 < c) (m : Measurable f)
    (lo : ∀ v, ‖v‖ < c → f v = 0) :
    (∫⁻ z, kernel R (fun r => ENNReal.ofReal r⁻¹) z * f (jump N k z)) ≤
      volume (closedBall (0:R3) R) * (ENNReal.ofReal c⁻¹ * ∫⁻ v, f v) := by
  apply disintegrate R hn k (by fun_prop) m
  intro A p
  have u (r : ℝ) (hr : r < c) : (if 0 ≤ r then profile f r else 0) = 0 := by
    split
    next i =>
      unfold profile average
      have e (g : Rotation.SO) : f (act g (r • axis)) = 0 := by
        apply lo
        rwa [LinearIsometryEquiv.norm_map,norm_smul,axis_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg i]
      simp_rw [e,lintegral_zero]
    rfl
  have d := radial p h (f:=fun r => if 0 ≤ r then profile f r else 0)
    (Measurable.ite measurableSet_Ici (prof_meas m) measurable_const) u
  simpa only [Real.sqrt_nonneg,norm_nonneg,↓reduceIte,prof_int m] using d

theorem push (R : ℝ) (hn : 0 < N) (k : Bool) (m : Measurable f) :
    (∫⁻ z, kernel R (fun _ => 1) z * f (jump N k z)) ≤
      volume (closedBall (0:R3) R) * ∫⁻ v, f v := by
  apply disintegrate R hn k measurable_const m
  intro A p
  simpa only [one_mul,prof_int m] using unweighted p (prof_meas m)

end
end CoulombR12.ScatteringLaw
