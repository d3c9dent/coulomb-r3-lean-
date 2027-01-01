import CoulombR12.IntervalDetails.Factor
import CoulombR12.PaperPowers.Loss

/-! The earlier parameter inequalities imply the exponent comparison used in the recent branch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

open PaperPowers

theorem room {J₀ : ℕ} (h : Earlier w J₀ ψ ε) : ψ/100 ≤ w.p.a := by
  have z := h.marks.fine.trans_le ((min_le_right ..).trans (min_le_left ..))
  have g : (1:ℝ) ≤ ((w.g:ℝ)+1)^2 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have k : ψ ≤ theta J₀ ψ := by
    unfold theta
    linarith only [h.marks.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J₀) h.marks.pos.le]
  have l : (10:ℝ)^8 * ψ < w.p.lam := lt_of_le_of_lt
    (mul_le_mul (le_mul_of_one_le_right (by norm_num) g) k h.marks.pos.le (by positivity)) z
  rw [w.p.a_eq]
  linarith only [l,h.marks.pos]

end
end CoulombR12.IntervalDetails
