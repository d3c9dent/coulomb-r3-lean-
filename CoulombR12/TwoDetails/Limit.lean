import CoulombR12.TwoDetails.Sharp
import CoulombR12.Route.Rates

/-! The printed logarithmic radial floor dominates b₀ for every fixed constant. Keep μ fixed before sending N to infinity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

theorem separated (cp : 0 < C) (m : 0 < μ) :
    (base μ) =o[atTop] (fun N : ℝ => floor N μ C) := by
  apply isLittleO_iff.mpr
  intro ε ep
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Route.absorb (C/ε^2) 1 (by positivity) m] with N hn a
  have np := zero_lt_one.trans hn
  have lg := Real.log_pos hn
  have d := Real.sqrt_pos.mpr (mul_pos cp lg)
  have b : 0 < base μ N := Real.rpow_pos_of_pos np _
  have y : 0 < Marks.raw N (-μ/2) := Real.rpow_pos_of_pos np _
  rw [Real.norm_of_nonneg b.le,Real.norm_of_nonneg (show 0 ≤ floor N μ C from
    (div_pos y d).le),floor,←mul_div_assoc,le_div_iff₀ d]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),base,Marks.raw,←Real.rpow_mul_natCast np.le,
    ←Real.rpow_mul_natCast np.le]
  push_cast
  simp only [Real.rpow_zero,mul_one,Real.rpow_one] at a
  have c : C * Real.log N ≤ ε^2 * N^μ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at a
    rwa [mul_comm (ε^2)]
  refine (mul_le_mul_of_nonneg_left c (by positivity :
    0 ≤ N^((-(1/2:ℝ)-μ)*2))).trans_eq ?_
  rw [mul_left_comm,←Real.rpow_add np]
  congr 2
  ring

end
end CoulombR12.TwoDetails
