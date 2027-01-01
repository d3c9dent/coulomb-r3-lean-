import CoulombR12.Hierarchy.Base

/-! The coarse budget leaves uniform room for ranks, counting and each physical edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hierarchy
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Hypotheses returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
variable {ψ x : ℝ}
open Scales (levels)
open VelocityTest (Row)
open Interior (overhead)

lemma mu : 0 < μ₁ ∧ 10000*μ₁ ≤ Opening.rate ∧ 100*Opening.rate ≤ Initial.ud ∧
    α₀ = 50*μ₁ ∧ μ₁ < 1/10^24 ∧ Initial.ud ≤ 1/100 := by
  norm_num [μ₁,μ₀,d₀,Fan.η,Monitor.α₀,Initial.ud,Opening.rate]

lemma max_le (w : Coordinates.Range) : Scales.maximum w ≤ w.p.nu :=
  (Scales.first_upper _ _ _).trans (by linarith [w.p.hnu_pos])

lemma Fine.step (h : Fine w τ ε) : τ ≤ w.p.nu/10^8 :=
  h.level.le.trans (div_le_div_of_nonneg_right (upper ..) (by norm_num))

lemma Fine.nu (h : Fine w τ ε) : τ ≤ w.p.nu := by linarith [h.step,w.p.hnu_pos]

structure Link (w : Coordinates.Range) (A : Graph.Settings) : Prop where
  kappa : A.κ = α₀/2
  a : A.a = w.p.a
  zeta : A.ζ = w.ζ

variable (p : Coarse w ψ r M₀)
include p
lemma Coarse.amount : 10^12*ψ ≤ w.p.lam := by
  have h := p.small
  rw [w.p.a_eq] at h
  linarith

lemma Coarse.pos : 0 < ψ := by linarith [p.fine,w.p.hnu_pos]
lemma Coarse.tiny : 10^20*ψ ≤ μ₁ := by linarith only [p.amount,p.lam]
lemma Coarse.counted (h : Fine w τ ε) : 10*τ+24*w.p.nu*w.g ≤ ψ := by
  linarith only [p.fineCount,h.nu,p.fine,p.pos]

lemma Coarse.level : w.ζ < μ₁ := by linarith only [p.zeta,p.lam,mu.1]
lemma Coarse.fresh : 4*w.α ≤ α₀ := by linarith only [mu.2.2.2.1,p.tiny,p.alpha,mu.1]
lemma Coarse.first : ψ ≤ 1/10^24 := by linarith only [p.tiny,mu.2.2.2.2.1]
lemma Coarse.charge : Seeds.affordable w w.p.nu := by
  unfold Seeds.affordable
  have h : 0 ≤ w.p.lam-w.p.nu := by linarith [w.p.hlam_pos,w.p.hnu_lt]
  linarith only [p.count,Tree.pos,mul_nonneg h (Nat.cast_nonneg (α:=ℝ) w.g)]

lemma Coarse.plain_cost : Budget.Conditions w w.p.nu r M₀ :=
  Budget.conditions w.p.hnu_pos (by linarith [w.p.hlam_pos,w.p.hnu_lt]) p.threshold p.count

lemma Coarse.spacing : 4*w.α < min (α₀/2) (10*w.p.a) := by
  apply lt_min
  · linarith only [p.tiny,p.alpha,mu.1,mu.2.2.2.1]
  linarith only [p.alpha,p.small,p.pos]

end
end CoulombR12.Hierarchy
