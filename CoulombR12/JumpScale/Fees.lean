import CoulombR12.JumpScale.Bound
import CoulombR12.CrudeMark.Capacity
import CoulombR12.JumpReading.Reading

/-! All constants are fixed before choosing the sample size. -/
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

open Returns (growth)
variable {cal₀ : Calibration F.base}

def factor (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base) (C₇ : ℝ) :=
  growth F.toDensity * (ForceGap.flight F.base w +
    ((|debit cal C₇|+2)*(Marks.constant F.base w.β + 1)+bulkTraceConst F.base w.β))

structure Fees (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (C₇ τ N : ℝ) : Prop extends Small cal C₇ w.β τ N where
  log : heightCost cal C₇ * Real.log N ≤ N^τ
  step : margin cal C₇ w.β ≤ N^τ
  cost₀ : factor F w cal C₇ ≤ N^τ
  cheap : 2 ≤ N^(1/20:ℝ)

theorem fees (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (C₇ : ℝ) (tp : 0 < τ) : ∀ᶠ N : ℝ in atTop, Fees F w cal C₇ τ N := by
  have z := tendsto_rpow_atTop tp
  filter_upwards [small cal C₇ w.β tp,
    PinMoment.log_budget tp (abs_nonneg (heightCost cal C₇)) 1,
    z.eventually_ge_atTop (margin cal C₇ w.β),z.eventually_ge_atTop (factor F w cal C₇),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually_ge_atTop 2] with N h l v r k
  rw [pow_one,Real.rpow_zero,mul_one] at l
  exact ⟨h,(mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith [h.size]))).trans l,v,r,k⟩

end
end CoulombR12.JumpScale
