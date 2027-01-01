import CoulombR12.Excisions.Scale
import CoulombR12.ChordData.Pin
import CoulombR12.LaunchDetails.Log

/-! The point scale and the actual lower weight yield the manuscript power before a sharp launch. The speed may be half the velocity cutoff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Passages
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open Excisions (gap radius)
open Filter Asymptotics
variable {a T : ℝ} {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a T}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {i l : Fin n} {e : RoughPin}
    {N q r w d v C t y α : ℝ}

def exponent (d : ℝ) := -(1/2:ℝ)+d+Fan.α₀/2+ud

theorem point (np : 0 < N) (qp : cut N / 2 ≤ q) (lo : N^(-Fan.α₀) ≤ w)
    (p : r*q ≤ Pins.scaleBudget N d w) :
    r ≤ N^(-(1/2:ℝ)+d)/(Real.sqrt w * q) ∧
    N^(-(1/2:ℝ)+d)/(Real.sqrt w * q) ≤ 2*N^(exponent d) := by
  have wp := (Real.rpow_pos_of_pos np _).trans_le lo
  have cp : 0 < cut N := Real.rpow_pos_of_pos np _
  have q₀ : 0 < q := (half_pos cp).trans_le qp
  have x : Pins.scaleBudget N d w = N^(-(1/2:ℝ)+d)/Real.sqrt w := by
    unfold Pins.scaleBudget
    rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.rpow_neg wp.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]
  constructor
  · rw [←div_div,le_div_iff₀ q₀,←x]
    exact p
  refine (div_le_div_of_nonneg_left (by positivity)
    (mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos np _)) (half_pos cp))
    (mul_le_mul (Real.sqrt_le_sqrt lo) qp (half_pos cp).le (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul np.le,cut,←mul_div_assoc,div_div_eq_mul_div,
    ←Real.rpow_add np]
  rw [mul_comm (N ^ _),mul_div_assoc,←Real.rpow_sub np]
  unfold exponent
  ring_nf

end
end CoulombR12.OrdinaryPins
