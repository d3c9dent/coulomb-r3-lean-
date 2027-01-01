import CoulombR12.OrdinaryPins.Uniform
import CoulombR12.FineGate.Gate
import CoulombR12.Probe.Long

/-! Apply the tested longest-prefix estimate to the full time and velocity measure and retain the two printed exponents separately. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TriangleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Orbit
open Returns Probe Exceptional
open CoulombR3.Section2.Background
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open LaunchTest (fine tolerance)
open scoped RealInnerProductSpace
attribute [local irreducible] Density.move
variable {n : ℕ} {a T C N L r p q R Q D c d s t : ℝ} {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {X Y : ℝ → PhasePoint} {Z : ℝ → R3} {P : GroupSystem n} {i j k : Fin n}

def rate (N : ℝ) := N^(-2*ud)+N^(ud-10^(-(12:ℤ)))
def prefactor (T : ℝ) := max (T * (257 * unitBallVolumeR3)) 1

theorem split (tn : 0 ≤ T) (np : 0 < (n:ℝ)) :
    Gate.splitCost T (cut n) (tolerance n) ≤ ENNReal.ofReal (prefactor T * rate n) := by
  have k : 0 ≤ 257 * unitBallVolumeR3 := mul_nonneg (by norm_num) unitBallVolumeR3_nonneg
  have h : cut n ^ 2 = (n:ℝ)^(-2*ud) := by
    rw [cut,←Real.rpow_mul_natCast np.le]
    norm_num
    ring_nf
  have a : (cut n)⁻¹ * tolerance n = (n:ℝ)^(ud-10^(-(12:ℤ))) := by
    rw [cut,tolerance,Real.rpow_neg np.le,inv_inv,←Real.rpow_add np]
    norm_num
    ring_nf
  have cp : 0 < cut n := Real.rpow_pos_of_pos np _
  have l : 0 < tolerance n := Real.rpow_pos_of_pos np _
  rw [Gate.splitCost,Real.volume_Icc,sub_zero,←ENNReal.ofReal_mul tn,
    ←ENNReal.ofReal_mul (inv_pos.mpr cp).le,
    ←ENNReal.ofReal_add (by positivity) (by positivity),a,h,←mul_assoc,rate,mul_add]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    (le_mul_of_one_le_left (by positivity) (le_max_right ..)))

theorem far (chk : Comparison.Check F S c d D 0 n) (m : ℕ)
    (np : 0 < (n:ℝ)) (rp : 0 < R) (xc : Continuous X) (x : R3) (Z : ℝ → R3)
    (w : p ≤ fine n) :
    (volume.prod (roughPinVelocityLaw R)) ((FineGate.gate chk m).fixedHit X x Z p) ≤
      ENNReal.ofReal (prefactor T * rate n) := by
  refine ((FineGate.gate chk m).far xc rp (Real.rpow_pos_of_pos np _ : 0 < cut n)
    ?_ x Z).trans (split F.origin.2 np)
  change p + 0 ≤ fine n
  rwa [add_zero]

end
end CoulombR12.TriangleDetails
