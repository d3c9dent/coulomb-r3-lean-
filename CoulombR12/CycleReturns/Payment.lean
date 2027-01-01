import CoulombR12.CycleReturns.Radius

/-! Pay the exact translated multiplier, also with the intervening kernel at power 1+200μ. The endpoint measure is charged once, after the path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

open Marks (raw)
open UnmarkedTable (fixedP)

theorem multiplier_bound (nn : 1 ≤ N) (mp : 0 ≤ μ) (lp : 0 ≤ L)
    (heavy : 48*μ ≤ x) (cost : U.cost ≤ L*raw N (x/2)) :
    multiplier U (fixedP N μ) ≤ (1+L)^((3:ℝ)/2)*N^(3*x/4) := by
  have h := TreeReturns.lift (y:=24*μ) nn lp cost (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn
    (by linarith)) (by positivity))

theorem kept (nn : 1 ≤ N) (mp : 0 ≤ μ) (lp : 0 ≤ L)
    (heavy : 48*μ ≤ x) (cost : U.cost ≤ L*raw N (x/2)) :
    N^(-x+ℓ) * (fixedP N μ ^ 2 * multiplier U (fixedP N μ)) ≤
      (1+L)^((3:ℝ)/2) * N^(-1-x/4+ℓ+48*μ) := by
  have np := zero_lt_one.trans_le nn
  rw [←UnmarkedTable.fixed_small np]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (multiplier_bound nn mp lp heavy cost) (sq_nonneg _))
      (Real.rpow_nonneg np.le _)).trans_eq ?_
  ring

theorem omitted (nn : 1 ≤ N) (mp : 0 ≤ μ) (lp : 0 ≤ L)
    (heavy : 48*μ ≤ x) (cost : U.cost ≤ L*raw N (x/2)) :
    N^(-x+ℓ) * (N^(1+200*μ) * (fixedP N μ ^ 4 * multiplier U (fixedP N μ))) ≤
      (1+L)^((3:ℝ)/2) * N^(-1-x/4+ℓ+296*μ) := by
  have np := zero_lt_one.trans_le nn
  rw [←UnmarkedTable.omitted np]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (multiplier_bound nn mp lp heavy cost)
      (by positivity : 0 ≤ fixedP N μ ^ 4)) (Real.rpow_nonneg np.le _))
      (Real.rpow_nonneg np.le _)).trans_eq ?_
  ring

end
end CoulombR12.CycleReturns
