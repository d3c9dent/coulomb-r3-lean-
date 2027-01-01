import CoulombR12.JumpScale.Input

/-! Uniform return radii for either sign of the time interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

lemma compare (nn : 1 ≤ N) (qp : 0 < q) (x : q ≤ Q) (y : δ ≤ ρ) :
    wide N δ Q ≤ wide N ρ q := by
  have p := zero_lt_one.trans_le nn
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt x)) (Real.rpow_le_rpow_of_exponent_le nn y)
      (by positivity) (Marks.radius_pos p qp).le

lemma scale (nn : 1 ≤ N) (qp : 0 < q) (qu : q ≤ 1) (dp : 0 ≤ δ) (y : δ ≤ ρ) :
    amount B β N δ q ≤ (Marks.constant B β + 1) * wide N ρ q := by
  rw [amount,add_mul,one_mul]
  have np := zero_lt_one.trans_le nn
  refine add_le_add (mul_le_mul_of_nonneg_left ((Marks.split np qp qu).trans
    (compare nn qp le_rfl y)) (Marks.const_pos B β).le) ?_
  exact le_mul_of_one_le_right (Marks.radius_pos np qp).le
    (Real.one_le_rpow nn (dp.trans y))

def margin (cal : Calibration B) (C₇ β : ℝ) :=
  2 * |drift cal C₇| * (Marks.constant B β+1)+1

lemma allow (fee : margin cal C₇ β ≤ N^τ) (nn : 1 ≤ N)
    (qp : 0 < q) (qu : q ≤ 1) (x : q ≤ Q) (dp : 0 ≤ δ)
    (y : δ+τ ≤ ρ) (z : ν+τ ≤ ρ) :
    let u := drift cal C₇ * amount B β N δ q
    u + wide N ν Q + u ≤ wide N ρ q := by
  have np := zero_lt_one.trans_le nn
  have l := Marks.const_pos B β
  have h := Marks.radius_pos np qp
  have j := mul_le_mul (le_abs_self (drift cal C₇))
    (scale (B:=B) (β:=β) nn qp qu dp (show δ ≤ ρ-τ by linarith))
    (by unfold amount Marks.raw;positivity) (abs_nonneg _)
  have k := compare nn qp x (show ν ≤ ρ-τ by linarith)
  have i := mul_le_mul_of_nonneg_right fee (Marks.wide_pos (d:=ρ-τ) np qp).le
  have eq : N^τ * wide N (ρ-τ) q = wide N ρ q := by
    rw [wide,wide,mul_left_comm,←Real.rpow_add np,add_sub_cancel]
  rw [eq,margin] at i
  dsimp only
  linarith only [j,k,i]

lemma pin (budget : heightCost cal C₇ * Real.log P.N ≤ P.N^τ) (h : f.p ≤ p) :
    heightCost cal C₇ * Real.log P.N * f.p ≤ p*P.N^τ := by
  rw [mul_comm p]
  exact mul_le_mul budget h f.p_pos.le (by positivity [P.hN])

lemma velocity (x : f.Q ≤ 2*q) :
    speedCost cal β * f.Q ≤ 2*speedCost cal β * q := by
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left x (by unfold speedCost;positivity)

end
end CoulombR12.JumpScale
