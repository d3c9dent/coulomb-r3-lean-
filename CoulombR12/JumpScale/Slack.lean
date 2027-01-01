import CoulombR12.JumpScale.Power

/-! The external primitive is estimated at its absolute scale before division by the speed. -/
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

def amount (B : VlasovBackground) (β N δ q : ℝ) :=
  Marks.constant B β * Marks.raw N δ + radius N q

structure Small (cal : Calibration B) (C₇ β τ N : ℝ) : Prop where
  size : 3 ≤ N
  slow : 4 ≤ N^τ
  cost : Marks.constant B β + 2 ≤ N^τ
  theta : cal.theta^2 ≤ N^τ
  lag : 8/cell B.T B.L0 ≤ N^τ
  fit : 2*cal.Cq*C₇ ≤ N^τ
  bound : 2*CoreEstimate.inner cal C₇ / slope cal.c C₇ < N^τ

theorem small (cal : Calibration B) (C₇ β : ℝ) (tp : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, Small cal C₇ β τ N := by
  have z := tendsto_rpow_atTop tp
  filter_upwards [eventually_ge_atTop (3:ℝ),z.eventually_ge_atTop 4,
    z.eventually_ge_atTop (Marks.constant B β+2),z.eventually_ge_atTop (cal.theta^2),
    z.eventually_ge_atTop (8/cell B.T B.L0),z.eventually_ge_atTop (2*cal.Cq*C₇),
    z.eventually (eventually_gt_atTop (2*CoreEstimate.inner cal C₇ / slope cal.c C₇))]
    with N a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩

lemma amount_small (p : Small cal C₇ β τ P.N) (qp : 0 < q) (x : f.Q ∈ Icc q (2*q))
    (low : P.N^(-(1/3:ℝ)) ≤ f.Q) (du : δ+2*τ ≤ 1/6)
    (r : radius P.N f.Q * P.N^(2*τ) ≤ f.Q) :
    amount B β P.N δ q * P.N^τ ≤ f.Q := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [p.size]
  have u : Marks.raw P.N δ * P.N^(2*τ) ≤ f.Q := by
    rw [Marks.raw,←Real.rpow_add np]
    exact (Real.rpow_le_rpow_of_exponent_le nn (by linarith)).trans low
  have g := mul_le_mul_of_nonneg_right (scaled nn qp x).2
    (Real.rpow_pos_of_pos np (2*τ)).le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np τ)
  rw [amount,mul_assoc,←Real.rpow_add np,←two_mul,add_mul,mul_assoc]
  have c := Marks.const_pos B β
  apply (add_le_add (mul_le_mul_of_nonneg_left u c.le) g).trans
  have l := mul_le_mul_of_nonneg_left p.cost f.hQ.le
  linarith only [l,r]

end
end CoulombR12.JumpScale
