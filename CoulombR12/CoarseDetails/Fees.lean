import CoulombR12.CoarseDetails.Acceleration

/-! An explicit logarithmic coefficient independent of the number of transfers and of the box exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoarseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Returns Probe Exceptional Passages Monitor Sync Passages.Angles Route
open Primitive PinMoment
variable {n : ℕ} {a T D R C L N t s K M : ℝ} {F : FlowData a T}
  {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}
  {i : Fin n} {V : Type u} [Fintype V] [DecidableEq V]
  {p : V → RoughPin} {b : Frame V a T} {σ : V → Fin n}
  {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
  {g : ℝ → R3} {d : ℝ}
set_option synthInstance.maxSize 8192
attribute [local irreducible] Density.move Force.go

def factor (F : FlowData a T) (r₁ : Coordinates.Range) (M K L : ℝ) :=
  2*Real.exp ((1+F.C)*(M+2))*(2*(K+1)*(2+2*bulkK0 r₁.β)+K*(4*L))

lemma factor_nn (F : FlowData a T) (r₁ : Coordinates.Range) (M : ℝ)
    (kp : 0 ≤ K) (lp : 0 ≤ L) : 0 ≤ factor F r₁ M K L := by
  unfold factor
  positivity

def scale (N d : ℝ) := N^(-(1/8:ℝ))+boxScaleP0 N d

theorem fees (F : FlowData a T) (r₁ : Coordinates.Range) (M : ℝ) (n₃ : 3 ≤ N)
    (kp : 0 ≤ K) (lp : 0 ≤ L) (_rn : 0 ≤ R) (rg : R ≤ K*Real.log N)
    (dn : 0 ≤ D) (dg : D ≤ L*boxScaleP0 N d) :
    2*Primitive.budget full F r₁ M R D N ≤ factor F r₁ M K L * Real.log N * scale N d := by
  have y := (one_lt_log_of_three_le n₃).le
  have ln := zero_le_one.trans y
  have b := boxScaleP0_pos (d:=d) (show 0 < N by linarith)
  have p : 0 ≤ N^(-(1/8:ℝ)) := Real.rpow_nonneg (by linarith) _
  have sc : 0 ≤ scale N d := add_nonneg p b.le
  have px : Primitive.price full N ≤ scale N d := le_add_of_nonneg_right b.le
  have bx : boxScaleP0 N d ≤ scale N d := le_add_of_nonneg_left p
  have ds := dg.trans (mul_le_mul_of_nonneg_left bx lp)
  have m : 0 ≤ 2+2*bulkK0 r₁.β := by positivity
  have mp : 0 ≤ (2+2*(bulkK0 r₁.β:ℝ))*Primitive.price full N := mul_nonneg (by positivity) p
  unfold Primitive.budget Primitive.cost
  calc
    _ ≤ 2*(Real.exp ((1+F.C)*(M+2)) *
        (2*(K*Real.log N+Real.log N)*((2+2*bulkK0 r₁.β)*scale N d) +
          K*Real.log N*(4*(L*scale N d)))) := by gcongr
    _ = _ := by unfold factor; ring

theorem scale_bound (n₃ : 3 ≤ N) (dh : d ≤ 1/8) :
    scale N d ≤ 2 * N^(-(1/8:ℝ)) := by
  rw [scale,boxScaleP0_eq_rpow (by linarith : 0 < N),two_mul]
  exact add_le_add le_rfl
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

end
end CoulombR12.CoarseDetails
