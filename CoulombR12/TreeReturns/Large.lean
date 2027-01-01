import CoulombR12.TreeReturns.Gains
import CoulombR12.ExtraCost.Power

/-! Use the actual translated two-flight multiplier, including the additive one. At v₀/5 the cost has -b/4 and +v₀/10 with the exact loss from the table. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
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

open Marks (raw)
variable {U : Returns.Force T}

theorem lift (nn : 1 ≤ N) (lp : 0 ≤ L)
    (cost : U.cost ≤ L*raw N (b/2)) (tol : y ≤ b/2) :
    multiplier U (raw N y) ≤ (1+L)^((3:ℝ)/2)*N^((b/2-y)*(3/2)) := by
  have np := zero_lt_one.trans_le nn
  have rp := FixedForce.pos np y
  rw [multiplier,Real.rpow_mul np.le,←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity [U.cost_nn]) _ (by norm_num)
  have d := div_le_div_of_nonneg_right cost rp.le
  rw [mul_div_assoc,raw,raw,←Real.rpow_sub np,show -(1/2:ℝ)+b/2-(-(1/2:ℝ)+y) = b/2-y by ring] at d
  rw [add_mul,one_mul]
  exact add_le_add (Real.one_le_rpow nn (sub_nonneg.mpr tol)) d

theorem with_inverse (nn : 1 ≤ N) (lp : 0 ≤ L) (cost : U.cost ≤ L*raw N (b/2))
    (tol : y ≤ b/2) (x : ℝ) :
    N^x * (raw N y ^ 2 * multiplier U (raw N y)) ≤
      (1+L)^((3:ℝ)/2) * N^(-1+x+3*b/4+y/2) := by
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lift nn lp cost tol) (sq_nonneg _)) (Real.rpow_nonneg np.le x)).trans_eq ?_
  rw [mul_left_comm (raw N y ^ 2),mul_left_comm (N^x),raw,←Real.rpow_mul_natCast np.le,
    ←Real.rpow_add np,←Real.rpow_add np]
  congr 2
  push_cast
  ring

theorem extra (nn : 1 ≤ N) (qu : Q ≤ 1) (lp : 0 ≤ L)
    (cost : U.cost ≤ L*raw N (b/2)) (a₀ : -v/20-δ ≤ a)
    (b₀ : v-δ ≤ b) (loss : δ ≤ v/10) (vp : 0 < v) :
    Q * N^(-a-b) * (raw N (v/5) ^ 2 * multiplier U (raw N (v/5))) ≤
      (1+L)^((3:ℝ)/2) * N^(-1-a-b/4+v/10) ∧
    -1-a-b/4+v/10 ≤ -1-v/10+5*δ/4 := by
  have np := zero_lt_one.trans_le nn
  refine ⟨?_,by linarith⟩
  rw [mul_assoc]
  have m := Returns.Chart.multiplier_pos U (FixedForce.pos np (v/5))
  have u := with_inverse (y:=v/5) nn lp cost (by linarith) (-a-b)
  refine (mul_le_of_le_one_left (by positivity) qu).trans (u.trans_eq ?_)
  congr 2
  ring

end
end CoulombR12.TreeReturns
