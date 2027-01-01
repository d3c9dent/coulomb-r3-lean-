import CoulombR12.ClampedField.Majorants
import CoulombR12.ClampedField.Inverse

/-! Volterra representation using the whole continuous velocity path. Its spatial difference vanishes linearly at the pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (V W : Path H R3)

def track (s : Seg H) := y + volumePrim a₀ V s

lemma move (s : Seg H) : ‖track a₀ y V s-track a₀ y W s‖ ≤ s.val * ‖V-W‖ := by
  rw [track,track,add_sub_add_left_eq_sub]
  change ‖(volumePrim a₀ V - volumePrim a₀ W) s‖ ≤ _
  rw [←map_sub,vol_apply]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=‖V-W‖) (fun _ _ => (V-W).norm_coe_le_norm _)).trans_eq
  rw [sub_zero,abs_of_nonneg s.property.1,mul_comm]

def around (H : ℝ) (y : R3) : Path H (ℝ × R3) :=
  ⟨fun s => (P.radius s.val,y),by unfold radius;fun_prop⟩

def data :=
  P.around H y + app (CoulombR3.Section3.Orbit.const (Seg H)
    (ContinuousLinearMap.inr ℝ ℝ R3)) (volumePrim a₀ V)

lemma data_at (s : Seg H) : P.data a₀ y V s = (P.radius s.val,track a₀ y V s) := by
  change (P.radius s.val+0,y+volumePrim a₀ V s) = _
  rw [add_zero]
  rfl

lemma data_regular : ContDiff ℝ ∞ (P.data a₀ y) := by
  unfold data
  exact contDiff_const.add ((ContinuousLinearMap.contDiff _).comp (ContinuousLinearMap.contDiff _))

lemma data_pos : P.data a₀ y V ∈ tube (Seg H) {z : ℝ × R3 | 0 < z.1} := by
  intro s _
  rw [data_at]
  exact P.rad s.property.1

def input : Path H R3 :=
  P.n⁻¹ • act (uncurry cutoff) (P.data a₀ y V)

lemma input_at (s : Seg H) :
    P.input a₀ y V s = P.force s.val (track a₀ y V s) := by
  rw [input,smul_apply,act_apply joint.continuousOn (P.data_pos a₀ y V),data_at]
  rfl

theorem input_smooth : ContDiff ℝ ∞ (P.input a₀ y) := by
  exact (contDiff_const (c:=P.n⁻¹)).smul
    ((smooth_act (I:=Seg H) (isOpen_lt continuous_const continuous_fst) joint).comp_contDiff
      (P.data_regular a₀ y) (P.data_pos a₀ y))

end Scale

end
end CoulombR12.ClampedField
