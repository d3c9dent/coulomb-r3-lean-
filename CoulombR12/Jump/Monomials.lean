import CoulombR12.Jump.Powers
import CoulombR12.Jump.Pair

/-! Power bounds for the radii, the velocity split and the inverse chart loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
variable {T R s t A C L D a c q M : ℝ} {P : Density T}

def exponent : ℝ := -(1/3000:ℝ)
def snapExp : ℝ := -(0.00095:ℝ)
def freeExp : ℝ := -(0.0015:ℝ)
def jumpExp : ℝ := -(0.04:ℝ)
def testExp : ℝ := -(0.000000000001:ℝ)
def logExp : ℝ := Initial.ud / 10

namespace Order

theorem reciprocal (s : ℝ) : Order (-s) (fun N : ℝ => ENNReal.ofReal (N^s)⁻¹) := by
  refine (power (-s)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N n
  rw [Real.rpow_neg n.le]

theorem ratio (C s t : ℝ) (k l : ℕ) : Order (s*k-t*l)
    (fun N : ℝ => ENNReal.ofReal (C * (N^s)^k / (N^t)^l)) := by
  refine (coeff C _).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N n
  rw [Real.rpow_sub n,Real.rpow_mul_natCast n.le,Real.rpow_mul_natCast n.le,mul_div_assoc]

theorem pow (C s : ℝ) (k : ℕ) : Order (s*k)
    (fun N : ℝ => ENNReal.ofReal (C * (N^s)^k)) := by
  refine (coeff C _).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N n
  rw [Real.rpow_mul_natCast n.le]

theorem quotient (C s t : ℝ) : Order (s-t)
    (fun N : ℝ => ENNReal.ofReal (C * (N^s/N^t))) := by
  refine (coeff C _).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N n
  rw [Real.rpow_sub n]

theorem logarithms (L q : ℝ) (h : 0 ≤ L) : Order logExp (Route.major L q) :=
  density _ _ h (by norm_num [logExp,Initial.ud])

theorem direct (P : Density T) (D : ℝ) (e : s ≤ freeExp) (et : t ≤ 0.0014) :
    Order (-(1.9:ℝ)*Initial.ud)
      (fun N : ℝ => Gate.amount P D (N^(-t)) (N^s) (Route.gain N) (N^testExp)) := by
  have i := (num T).mul (pow (257*unitBallVolumeR3) (-Initial.ud) 2)
  have b := (reciprocal (-Initial.ud)).mul (power testExp)
  have j := (quotient (Probe.price P D) s (-t)).mul (num T)
  refine (((i.add b).add j).weaken (t:=-(1.9:ℝ)*Initial.ud) ?_).congr ?_
  · norm_num [Initial.ud,testExp,freeExp] at *
    linarith
  filter_upwards with N
  simp only [Gate.amount,Gate.splitCost,Real.volume_Icc,sub_zero,Route.gain]

end Order


end
end CoulombR12.Jump
