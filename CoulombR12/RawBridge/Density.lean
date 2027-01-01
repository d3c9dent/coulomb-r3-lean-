import CoulombR3.Section3.VolumeLawControl
import CoulombR3.Section3.VolumeCompare

/-! The literal restored-bridge density and its comparison with the tightened version. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RawBridge
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Section2.Particles Diagonal Orbit Coordinates
variable {N T R a A s p d t : ℝ} {z z' : PhasePoint}

/-- The untightened density (eq:bridgepin). At zero velocity the inverse
is taken in the extended nonnegative reals. -/
def density (N d R a T : ℝ) (j : RoughPin) : ℝ≥0∞ :=
  if j ∈ FreePin.box a T (R+4) then
    (ENNReal.ofReal (Real.log N * (boxScaleP0 N d + ‖j.2.1‖)^3 * ‖j.2.2‖))⁻¹
  else 0

lemma measurable (N d R a T : ℝ) : Measurable (density N d R a T) := by
  unfold density
  exact Measurable.ite (box_meas ..) (by fun_prop) measurable_const

lemma held (N d R a T : ℝ) (g : Rotation.SO) (j : RoughPin) :
    density N d R a T (turn g j) = density N d R a T j := by
  simp [density,FreePin.box,FreePin.ball,Metric.mem_closedBall,turn,Rotation.act,rot_norm]

lemma tightened_le (hn : 3 ≤ N) (d R a T : ℝ) (j : RoughPin) :
    TreeVolume.bridge N d R a T j ≤ density N d R a T j := by
  have ln := log_pos_of_three_le hn
  have h : 0 < N := by linarith
  have s := boxScaleP0_pos (d:=d) h
  have v := bridgeScale_pos h d R j.2
  have w : ‖j.2.2‖ ≤ bridgeScale N d R j.2 := le_max_left ..
  have r := reach_pos j
  have q := reach_nn j
  unfold TreeVolume.bridge density
  split
  · rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    apply ENNReal.inv_le_inv.mpr
    apply ENNReal.ofReal_le_ofReal
    gcongr
  exact le_rfl

/-- Dominance everywhere in a bridge cell, including at cancelled
positions and at zero representative velocity. -/
theorem dominates (m : Mark N R z)
    (e : s ≤ T) (tp : 0 < T) (ap : 0 < a) (p : 0 < A) (dp : 0 ≤ d)
    (f : N^(-(1/2:ℝ)-d) ≤ ‖z.1‖) (b : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (y : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    rate N a (blockLen T N) A s (t,z) ≤
      ENNReal.ofReal (surcharge N d T a R A) * density N d R a T (t,z') :=
  (m.bridge_cost e tp ap p dp f b y).trans (mul_le_mul' le_rfl (tightened_le m.big ..))

end
end CoulombR12.RawBridge
