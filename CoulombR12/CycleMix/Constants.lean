import CoulombR12.Lag.Physical

/-! All constants for the exceptional mixed integrals can be paid by fixed powers of log N, once the graph strength is fixed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

abbrev cost (N : ℝ) := Real.log N ^ 2

structure Prices (D : Calibration B) (w : Coordinates.Range) (b₀ : Settings) (N : ℝ) : Prop where
  one : 1 ≤ cost N
  strength : 1 ≤ b₀.A*Real.log N
  base : b₀.A*Real.log N ≤ cost N
  bulk : bulkTraceConst B w.β * (b₀.A*Real.log N) ≤ cost N
  side : D.K2 ≤ cost N
  cubic : D.K3 ≤ cost N
  up : Dates.cost D b₀ * Real.log N ≤ cost N
  low : b₀.A*Real.log N / D.lower ≤ cost N
  main : 2*(bulkTraceConst B w.β+1)/D.c *
    (1+2*(Real.log (1+D.theta)+Real.log N)/D.c) ≤ cost N

lemma log_pay (a b : ℝ) :
    ∀ᶠ N : ℝ in atTop, a*Real.log N+b ≤ cost N := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (|a|+|b|)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with N h j
  unfold cost
  nlinarith [le_abs_self a,le_abs_self b,mul_le_mul_of_nonneg_left j (abs_nonneg b)]

theorem prices (D : Calibration B) (w : Coordinates.Range) (b₀ : Settings) :
    ∀ᶠ n : ℕ in atTop, Prices D w b₀ n := by
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  let U := 2*(bulkTraceConst B w.β+1)/D.c
  filter_upwards [log_pay 0 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/b₀.A)),
    log_pay b₀.A 0,log_pay (bulkTraceConst B w.β*b₀.A) 0,log_pay 0 D.K2,log_pay 0 D.K3,
    log_pay (Dates.cost D b₀) 0,log_pay (b₀.A/D.lower) 0,
    log_pay (U*2/D.c) (U*(1+2*Real.log (1+D.theta)/D.c))]
    with N h l p q s t y a z
  refine ⟨by simpa using h,(div_le_iff₀' b₀.ap).mp l,by simpa using p,
    by simpa [mul_assoc] using q,by simpa using s,by simpa using t,by simpa using y,
    le_trans (le_of_eq ?_) a,le_trans (le_of_eq ?_) z⟩
  · ring
  unfold U
  ring


end
end CoulombR12.CycleMix
