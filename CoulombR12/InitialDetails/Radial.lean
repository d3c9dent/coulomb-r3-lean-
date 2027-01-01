import CoulombR3.Section3.StartPattern
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Finiteness of the two radial integrals at the exact exponent 2p < 3. -/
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

def power (p : ℝ) (x : R3) := ‖x‖^(-(2*p))
def density (p : ℝ) (z : PhasePoint) := power p z.1 * power p z.2

lemma power_nn (p : ℝ) (x : R3) : 0 ≤ power p x :=
  Real.rpow_nonneg (norm_nonneg _) _

lemma density_nn (p : ℝ) (z : PhasePoint) : 0 ≤ density p z :=
  mul_nonneg (power_nn ..) (power_nn ..)

lemma radial (hp : 2*p < 3) (R : ℝ) :
    IntegrableOn (power p) (FreePin.ball R) := by
  apply IntegrableOn.mono_set (t:=Metric.ball (0:R3) (R+1)) _ (closedBall_subset_ball (by linarith))
  refine integrableOn_ball_of_norm_le_rpow (C:=1) (α:=2*p) (by simp [R3])
    (by simpa [R3] using hp) (Eventually.of_forall fun x => ?_)
    (show Measurable (power p) by unfold power; fun_prop).aestronglyMeasurable
  rw [Real.norm_of_nonneg (power_nn ..),one_mul]
  rfl

theorem integral (hp : 2*p < 3) (R : ℝ) : IntegrableOn (density p) (box R) := by
  have i := radial hp R
  rw [IntegrableOn,box,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact Integrable.mul_prod i i

lemma exponent (y : ℝ) (hy : 0 ≤ y) (p : ℝ) :
    ((y^2)⁻¹)^p = y^(-(2*p)) := by
  rw [Real.inv_rpow (sq_nonneg _),Real.rpow_neg hy,← Real.rpow_natCast_mul hy]
  norm_num

end
end CoulombR12.InitialDetails
